import OMAReductions.R_Erdos263_erdos_263_parts_i_R4

/-!
Extends the LCM argument of R4 (the R3 team) with the Sylvester
obstruction of the R2 team. The tail estimates and integrality below
use their lemmas and follow the setup of R3.lcm_core.
-/
namespace Prefix263
open Filter Topology OMA.R_Erdos263_erdos_263_parts_i_R2

private lemma propagate (b : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 < T i)
    (recT : ∀ i, T i = 1 / b i + T (i+1))
    (K : ℝ) (hk : 0 < K) (n : ℕ)
    (close : ∀ i ≥ n, |(b i : ℝ) * T (i+1) / T i - 1| < 1 / K)
    (d : ℕ) (hd : 0 < d) (z : ℤ)
    (hz : (d : ℝ) * T n = z) (bound : (z : ℝ) ≤ K) :
    ∀ i ≥ n, (b i : ℝ) * T (i+1) = T i := by
  have step (i : ℕ) (hi : n ≤ i) (D : ℕ) (hD : 0 < D)
      (e : (D : ℝ) * T i = z) : ((D * b i : ℕ) : ℝ) * T (i+1) = z := by
    have pos : 0 < (D : ℝ) * T i := mul_pos (by positivity) (ht i)
    have small := mul_lt_mul_of_pos_right (close i hi) pos
    rw [← abs_of_pos pos, ← abs_mul] at small
    rw [abs_of_pos pos, e] at small
    have upper : 1 / K * (z : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hk, mul_one]
      exact bound
    have iden : ((b i : ℝ) * T (i+1) / T i - 1) * (z : ℝ) =
        (((b i : ℤ) * z - D - z : ℤ) : ℝ) := by
      push_cast
      rw [← e]
      have h := recT i
      have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
      rw [sub_mul, div_mul_eq_mul_div, ← mul_assoc _ (D : ℝ), mul_div_cancel_right₀ _ (ht i).ne']
      field_simp at h
      nlinarith [congrArg (fun x : ℝ => x * D) h]
    rw [iden] at small
    have gap : |(b i : ℤ) * z - D - z| < 1 := by exact_mod_cast small.trans_le upper
    have eq : (b i : ℤ) * z - D = z := by have := abs_lt.mp gap; omega
    have eq' : (b i : ℝ) * z - D = z := by exact_mod_cast eq
    have h := recT i
    have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    field_simp at h
    push_cast
    rw [← e] at eq' ⊢
    nlinarith [congrArg (fun x : ℝ => x * D) h]
  have aux : ∀ i ≥ n, ∃ D : ℕ, 0 < D ∧ (D : ℝ) * T i = z := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨d,hd,hz⟩
    | succ i hi ih =>
      obtain ⟨D,hD,e⟩ := ih
      exact ⟨_,Nat.mul_pos hD (hb i),step i hi D hD e⟩
  intro i hi
  obtain ⟨D,hD,e⟩ := aux i hi
  have h := step i hi D hD e
  push_cast at h
  rw [mul_assoc, ← e] at h
  exact mul_left_cancel₀ (by positivity : (D : ℝ) ≠ 0) h

private lemma impossible (b : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 < T i)
    (recT : ∀ i, T i = 1 / b i + T (i+1))
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (n : ℕ) (h : ∀ i ≥ n, (b i : ℝ) * T (i+1) = T i) : False := by
  have inv (i : ℕ) (hi : n ≤ i) : ((b i : ℝ) - 1) * T i = 1 := by
    have e := recT i
    have bi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    field_simp at e
    nlinarith [h i hi]
  have base : 2 ≤ b n := by
    by_contra! hlt
    have he : b n = 1 := by have := hb n; omega
    simpa [he] using inv n le_rfl
  have recB (i : ℕ) (hi : n ≤ i) : b (i+1) + b i = b i * b i + 1 := by
    have eq := inv i hi
    rw [← h i hi] at eq
    have e : (b (i+1) : ℝ) - 1 = ((b i : ℝ) - 1) * b i := by
      apply mul_right_cancel₀ (ht (i+1)).ne'
      rw [inv (i+1) (by omega), mul_assoc, eq]
    have r : (b (i+1) : ℝ) + b i = b i * (b i : ℝ) + 1 := by linarith
    exact_mod_cast r
  have shift : Tendsto (fun j : ℕ => n+j) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat n
  refine Erdos263Lam.sylvester_not_tendsto_one_nat
    (fun j => 2 ^ 2 ^ (n+j)) (fun j => b (n+j)) ?_ base ?_ ?_ (lim.comp shift)
  · exact Nat.le_self_pow (by positivity) _
  · intro j
    simp only [← Nat.add_assoc, pow_succ (2 : ℕ) (n+j), pow_mul, sq]
  · intro j
    exact recB (n+j) (by omega)

private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp

/-- Uniform integer gap for *any* denominator clearing the tail, including
the reduced denominator. No rationality assumption on the full series. -/
theorem gap (b : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 < T i)
    (recT : ∀ i, T i = 1 / b i + T (i+1))
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ d : ℕ, 0 < d → ∀ z : ℤ, (d : ℝ) * T n = z →
      1 ≤ (z : ℝ) * |(b n : ℝ) * T (n+1) / T n - 1| := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (ratio b T lim prodT) 1 one_pos)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro d hd z hz
  have bi : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
  have e := recT n
  field_simp at e
  have iden : ((b n : ℝ) * T (n+1) / T n - 1) * (z : ℝ) =
      (((b n : ℤ) * z - d - z : ℤ) : ℝ) := by
    push_cast
    rw [← hz, sub_mul, div_mul_eq_mul_div, ← mul_assoc _ (d : ℝ),
      mul_div_cancel_right₀ _ (ht n).ne']
    nlinarith [congrArg (fun x : ℝ => x * d) e]
  have zp : 0 < (z : ℝ) := hz ▸ mul_pos (by positivity) (ht n)
  rw [mul_comm, ← abs_of_pos zp, ← abs_mul, iden]
  by_contra! h
  have g : |(b n : ℤ) * z - d - z| < 1 := by exact_mod_cast h
  have gz : (b n : ℤ) * z - d - z = 0 := by have := abs_lt.mp g; omega
  rw [gz, Int.cast_zero] at iden
  have eq := (div_eq_iff (ht n).ne').mp
    (sub_eq_zero.mp ((mul_eq_zero.mp iden).resolve_right zp.ne'))
  have u : ((b n : ℝ) - 1) * T n = 1 := by nlinarith
  have hbn : 1 ≤ b n := hb n
  have hu : ((b n - 1 : ℕ) : ℝ) * T n = (↑(1 : ℤ) : ℝ) := by
    simpa [Nat.cast_sub hbn] using u
  have hd' : 0 < b n - 1 := by
    by_contra! hle
    rw [show b n - 1 = 0 by omega] at hu
    norm_num at hu
  apply impossible b T hb ht recT lim n
  refine propagate b T hb ht recT 1 one_pos n ?_ _ hd' 1 hu (by simp)
  intro i hi
  simpa [Real.dist_eq] using hN i (hn.trans hi)

/-- The normalized LCM may diverge if the tail-ratio error compensates for it. -/
theorem weighted (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (often : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      let T := fun i : ℕ => ∑' k : ℕ, (1:ℝ) / (b (i + k) : ℝ)
      (((Finset.range n).lcm b : ℕ) : ℝ) * |(b n : ℝ) * T (n+1) / T n - 1| <
        ε * ((2 ^ 2 ^ n : ℕ) : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hq : 0 < r.den := r.pos
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set L : ℕ → ℕ := fun n => (Finset.range n).lcm b with hL
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have hdvd : ∀ k n : ℕ, k < n → b k ∣ L n := fun k n hkn => Erdos263P1Lcm.b_dvd_L hkn
  have hLpos : ∀ n : ℕ, 0 < L n := by
    intro n
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have hTrec : ∀ n : ℕ, T n = (1:ℝ) / (b n) + T (n + 1) := by
    intro n
    have h := Erdos263P1Lcm.tail_eq hsum n
    simpa [T, Nat.add_assoc] using h
  have hTpos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n + k) : ℝ)) := by
      have h := (summable_nat_add_iff n).mpr hsum
      simpa [Nat.add_comm] using h
    refine hs.tsum_pos (fun k => by positivity) 0 ?_
    simp only [Nat.add_zero]
    exact div_pos one_pos (by exact_mod_cast hb n)
  have hS0 : T 0 = (r.num : ℝ) / r.den := by
    simpa [T, Rat.cast_def] using hr.symm
  have prodT := OMA263B.a_mul_T_tendsto_one b hb hrat hsum
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((gap b T hb hTpos hTrec hrat' prodT).and
      (prodT.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  obtain ⟨n,hn,hl⟩ := often (1 / (2 * r.den)) (by positivity) N
  obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := L) (T := T) hb hdvd hTrec hq hS0 n
  have g := (hN n hn).1 (r.den * L n) (Nat.mul_pos hq (hLpos n)) z
    (by rw [Nat.cast_mul]; exact hz)
  rw [← hz] at g
  let E := |(b n : ℝ) * T (n+1) / T n - 1|
  let A := ((2 ^ 2 ^ n : ℕ) : ℝ)
  change (L n : ℝ) * E < 1 / (2 * r.den) * A at hl
  have hq' : 0 < (r.den : ℝ) := by exact_mod_cast hq
  apply lt_irrefl (1:ℝ)
  calc
    1 ≤ (r.den : ℝ) * L n * T n * E := g
    _ = (L n * E) * (r.den * T n) := by ring
    _ < (1 / (2 * r.den) * A) * (r.den * T n) :=
      mul_lt_mul_of_pos_right hl (mul_pos hq' (hTpos n))
    _ = A * T n / 2 := by field_simp
    _ < 1 := by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]; exact (hN n hn).2

private lemma local_bound (b c t u v : ℝ) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (e : t = 1 / b + u) (f : u = 1 / c + v)
    (bt : b * t < 2) (cu : c * u < 2) (cv : c * v / u < 2) :
    |b * u / t - 1| ≤ (|b^2 - c| + 4*b) / c := by
  have E : b * t = 1 + b * u := by rw [e, mul_add, mul_one_div, div_self hb.ne']
  have F : c * u = 1 + c * v := by rw [f, mul_add, mul_one_div, div_self hc.ne']
  have bu : b * u < 1 := by linarith
  have lo : 1 ≤ b * t := by rw [E]; exact le_add_of_nonneg_right (by positivity)
  have h : b^2 * (c*v) ≤ 2*b := by
    calc
      _ ≤ b^2 * (2*u) := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hu).mp cv).le (by positivity)
      _ = 2*b * (b*u) := by ring
      _ ≤ 2*b := mul_le_of_le_one_right (by positivity) bu.le
  have iden : (b*u/t - 1) * (b*t) * c = b^2 - c + b^2 * (c*v) - b * (c*u) := by
    rw [sub_mul, div_mul_eq_mul_div, ← mul_assoc _ b t, mul_div_cancel_right₀ _ ht.ne', one_mul, E]
    linear_combination b^2 * F
  apply (le_div_iff₀ hc).mpr
  calc
    _ ≤ |b*u/t - 1| * (b*t) * c :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) lo) hc.le
    _ = |b^2 - c + b^2 * (c*v) - b * (c*u)| := by
      rw [← iden, abs_mul, abs_mul, abs_of_pos (mul_pos hb ht), abs_of_pos hc]
    _ ≤ _ := by
      have j := mul_le_mul_of_nonneg_left cu.le hb.le
      have k : 0 ≤ b^2 * (c*v) := by positivity
      have l : 0 ≤ b * (c*u) := by positivity
      exact abs_le.mpr ⟨by linarith [neg_le_abs (b^2-c)], by linarith [le_abs_self (b^2-c)]⟩

/-- A sufficient criterion involving only the prefix through index n+1. -/
theorem finite_error (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (often : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      (((Finset.range n).lcm b : ℕ) : ℝ) * (|(b n : ℝ)^2 - b (n+1)| + 4*b n) <
        ε * ((2 ^ 2 ^ n : ℕ) : ℝ) * b (n+1)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have prodT := OMA263B.a_mul_T_tendsto_one b hb hrat hsum
  have hTrec : ∀ n : ℕ, T n = (1:ℝ) / (b n) + T (n + 1) := by
    intro n
    have h := Erdos263P1Lcm.tail_eq hsum n
    simpa [T, Nat.add_assoc] using h
  have hTpos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n + k) : ℝ)) := by
      have h := (summable_nat_add_iff n).mpr hsum
      simpa [Nat.add_comm] using h
    refine hs.tsum_pos (fun k => by positivity) 0 ?_
    simp only [Nat.add_zero]
    exact div_pos one_pos (by exact_mod_cast hb n)
  have bt : Tendsto (fun n => (b n : ℝ) * T n) atTop (𝓝 1) := by
    have h := hrat'.mul prodT
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    unfold T
    field_simp
  have two : (1:ℝ) < 2 := by norm_num
  have small := bt.eventually (gt_mem_nhds two)
  have next := (tendsto_add_atTop_nat 1).eventually
    (small.and ((ratio b T hrat' prodT).eventually (gt_mem_nhds two)))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (small.and next)
  apply weighted b hb hrat
  intro ε he N
  obtain ⟨n,hn,hl⟩ := often ε he (max N M)
  obtain ⟨h₁,h₂,h₃⟩ := hM n ((le_max_right _ _).trans hn)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  have hc : 0 < (b (n+1) : ℝ) := by exact_mod_cast hb _
  have bound := local_bound (b n) (b (n+1)) (T n) (T (n+1)) (T (n+1+1))
    (by exact_mod_cast hb n) hc (hTpos _) (hTpos _) (hTpos _)
    (hTrec _) (hTrec _) h₁ h₂ h₃
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ hc).mpr hl

/-- A bounded subsequence of prefix LCM ratios suffices for irrationality. -/
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (C : ℝ) (hc : 0 < C)
    (often : ∀ N : ℕ, ∃ n ≥ N, (((Finset.range n).lcm b : ℕ) : ℝ) ≤ C * ((2 ^ 2 ^ n : ℕ) : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have prodT := OMA263B.a_mul_T_tendsto_one b hb hrat hsum
  apply weighted b hb hrat
  intro ε he N
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (ratio b T hrat' prodT) (ε/C) (by positivity))
  obtain ⟨n,hn,hl⟩ := often (max N M)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  have h := hM n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at h
  let A := ((2 ^ 2 ^ n : ℕ) : ℝ)
  calc
    _ ≤ C * A * |(b n : ℝ) * T (n+1) / T n - 1| :=
      mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ < C * A * (ε/C) := mul_lt_mul_of_pos_left h (by unfold A; positivity)
    _ = ε * A := by field_simp

/-- The extra term in the local estimate always vanishes after normalization. -/
private lemma negligible (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (((Finset.range n).lcm b : ℕ) : ℝ) * (4*b n) /
      (((2 ^ 2 ^ n : ℕ) : ℝ) * b (n+1))) atTop (𝓝 0) := by
  let A := fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ)
  let L := fun n : ℕ => (Finset.range n).lcm b
  let X := fun n : ℕ => (L n : ℝ) / (A n)^2
  have ha (n : ℕ) : 0 < A n := by unfold A; positivity
  have hs (n : ℕ) : A (n+1) = A n ^ 2 := by
    unfold A
    rw [OMA263B.a_succ, Nat.cast_mul, sq]
  have hi : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using hrat.inv₀ one_ne_zero
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hi.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).and
      (big.eventually (eventually_ge_atTop 4)))
  have step (n : ℕ) (hn : N ≤ n) : X (n+1) ≤ X n * (1/2) := by
    have d : L (n+1) ≤ b n * L n := by
      have lp : 0 < L n := Nat.pos_of_ne_zero
        (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
      apply Nat.le_of_dvd (Nat.mul_pos (hb _) lp)
      unfold L
      rw [Finset.range_add_one, Finset.lcm_insert]
      exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have h := (div_lt_iff₀ (ha n)).mp (hN n hn).1
    have k : (b n : ℝ) ≤ A n ^ 2 / 2 := by nlinarith [(hN n hn).2]
    have z : (L (n+1) : ℝ) ≤ A n ^ 2 / 2 * L n :=
      (show (L (n+1) : ℝ) ≤ b n * (L n : ℝ) by exact_mod_cast d).trans
        (mul_le_mul_of_nonneg_right k (by positivity))
    unfold X
    rw [hs]
    apply (div_le_div_of_nonneg_right z (by positivity : 0 ≤ (A n ^ 2)^2)).trans
    have := ha n
    exact le_of_eq (by field_simp)
  have lim : Tendsto X atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (X N)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => by unfold X; positivity) ?_
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      change X (n+1+N) ≤ X N * (1/2)^(n+1)
      rw [pow_succ, ← mul_assoc, Nat.succ_add]
      exact (step (n+N) (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have g := ((lim.mul hi).mul (hrat.comp (tendsto_add_atTop_nat 1))).mul_const 4
  simp only [zero_mul] at g
  refine g.congr' (Eventually.of_forall fun n => ?_)
  change X n * (b n / A n) * (A (n+1) / b (n+1)) * 4 = L n * (4 * (b n : ℝ)) / (A n * b (n+1))
  unfold X
  have := ha n
  have hc : 0 < (b (n+1) : ℝ) := by exact_mod_cast hb _
  rw [hs]
  field_simp

/-- Only the weighted deviation from exact squaring matters. -/
theorem square_error (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (often : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      (((Finset.range n).lcm b : ℕ) : ℝ) * |(b n : ℝ)^2 - b (n+1)| <
        ε * ((2 ^ 2 ^ n : ℕ) : ℝ) * b (n+1)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  apply finite_error b hb hrat
  intro ε he N
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((negligible b hb hrat).eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨n,hn,hl⟩ := often (ε/2) (half_pos he) (max N M)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  have hc : 0 < (b (n+1) : ℝ) := by exact_mod_cast hb _
  have small := (div_lt_iff₀ (by positivity)).mp (hM n ((le_max_right _ _).trans hn))
  rw [mul_add]
  linarith only [small,hl]

theorem frequent_squares (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (often : ∀ N : ℕ, ∃ n ≥ N, b (n+1) = b n ^ 2) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  apply square_error b hb hrat
  intro ε he N
  obtain ⟨n,hn,hs⟩ := often N
  refine ⟨n,hn,?_⟩
  rw [hs, Nat.cast_pow, sub_self, abs_zero, mul_zero]
  have := hb n
  positivity

end Prefix263
#print axioms Prefix263.irrational

#print axioms Prefix263.gap
#print axioms Prefix263.weighted
#print axioms Prefix263.finite_error
#print axioms Prefix263.square_error
#print axioms Prefix263.frequent_squares

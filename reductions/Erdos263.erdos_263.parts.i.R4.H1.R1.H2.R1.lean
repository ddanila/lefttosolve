import OMAReductions.R_Erdos263_erdos_263_parts_i_R4_H1_R1

/-
The parent proves a uniform integer gap via the Sylvester obstruction of
the R2 team and the R4 tail estimates. Here we eliminate the infinite tails
from that obstruction. A rational sum forces the weighted error in squaring
to stay away from zero, even when the normalized prefix LCM diverges.
In particular infinitely many exact squarings rule out rationality.
-/
namespace SquareError263
open Filter Topology OMA.R_Erdos263_erdos_263_parts_i_R2

private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp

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
    ((Prefix263.gap b T hb hTpos hTrec hrat' prodT).and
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


end SquareError263

namespace OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1_H2_R1
open Filter Topology

/-- Proved below. The test only uses the prefix through index n+1. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      (((Finset.range n).lcm b : ℕ) : ℝ) * |(b n : ℝ)^2 - b (n+1)| <
        ε * ((2 ^ 2 ^ n : ℕ) : ℝ) * b (n+1)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / b n)

/-- Residual case with a uniform lower bound on weighted square deviations. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
      C * ((2 ^ 2 ^ n : ℕ) : ℝ) < (((Finset.range n).lcm b : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    (∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
      ε * ((2 ^ 2 ^ n : ℕ) : ℝ) * b (n+1) ≤
        (((Finset.range n).lcm b : ℕ) : ℝ) * |(b n : ℝ)^2 - b (n+1)|) →
    Irrational (∑' n : ℕ, (1 : ℝ) / b n)

theorem small_error : H1 := SquareError263.square_error

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1.H2 := by
  intro small large b hb growth lim
  by_contra rational
  apply rational
  refine large b hb growth lim ?_
  by_contra fails
  push Not at fails
  exact rational (small b hb lim fails)

end OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1_H2_R1

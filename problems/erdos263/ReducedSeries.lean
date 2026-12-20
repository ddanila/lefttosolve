import Reduced
import OMAReductions.R_Erdos263_erdos_263_parts_i_R4_H1_R1

/-! Rationality forces the reduced-tail alternative, without any upper
rate assumption. The fresh denominator proof and initial tail setup
follow Series.lean, kept independent of its logarithmic criterion. -/
namespace ReducedSeries263
open Filter Topology OMA.R_Erdos263_erdos_263_parts_i_R2

def A (n : ℕ) : ℝ := ((2 ^ 2 ^ n : ℕ) : ℝ)
lemma ap (n : ℕ) : 0 < A n := by unfold A; positivity
lemma square (n : ℕ) : A (n+1) = A n ^ 2 := by
  unfold A
  rw [OMA263B.a_succ, Nat.cast_mul, sq]

/-- Include M in the prefix LCM. If every late denominator shares a
factor with M, the normalized augmented LCM is eventually decreasing. -/
private theorem coprime_term (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) (M : ℕ) (hm : 0 < M) :
    ∃ i, 1 < b i ∧ M.Coprime (b i) := by
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((inv.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).and
      (lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))).and
      (big.eventually (eventually_ge_atTop 2)))
  by_contra! h
  let L (n : ℕ) := (Finset.range n).lcm b
  let F (n : ℕ) := Nat.lcm M (L n)
  have fpos (i : ℕ) : 0 < F i := Nat.lcm_pos hm (Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne')))
  have step (i : ℕ) (hi : N ≤ i) : (F (i+1) : ℝ) ≤ A i * F i := by
    obtain ⟨⟨u,v⟩,w⟩ := hN i hi
    have bi : 0 < (b i : ℝ) := by exact_mod_cast hb i
    have bz : 1 < b i := by
      exact_mod_cast (show (1:ℝ) < b i by linarith [(div_lt_iff₀ bi).mp v])
    have g : 2 ≤ Nat.gcd (F i) (b i) := by
      have ne : Nat.gcd (F i) (b i) ≠ 1 :=
        fun e => h i bz (Nat.Coprime.of_dvd_left (Nat.dvd_lcm_left _ _) e)
      have := Nat.gcd_pos_of_pos_left (b i) (fpos i)
      omega
    have dv : F (i+1) ∣ Nat.lcm (F i) (b i) := by
      unfold F L
      rw [Finset.range_add_one, Finset.lcm_insert]
      exact Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
        (Nat.lcm_dvd (Nat.dvd_lcm_right _ _)
          ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)))
    have mul : 2 * F (i+1) ≤ F i * b i :=
      (Nat.mul_le_mul g (Nat.le_of_dvd (Nat.lcm_pos (fpos i) (hb i)) dv)).trans_eq
        (Nat.gcd_mul_lcm _ _)
    have mc : 2 * (F (i+1) : ℝ) ≤ (F i : ℝ) * b i := by exact_mod_cast mul
    linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ (ap i)).mp u).le
      (Nat.cast_nonneg (α := ℝ) (F i))]
  have fp : (0:ℝ) < F N := by exact_mod_cast fpos N
  apply rat
  apply Prefix263.irrational b hb lim (F N / A N) (div_pos fp (ap N))
  intro B
  have bound (i : ℕ) (hi : N ≤ i) : (F i : ℝ) ≤ F N / A N * A i := by
    induction i, hi using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (ap N).ne']
    | succ i hi ih =>
      rw [square]
      exact (step i hi).trans ((mul_le_mul_of_nonneg_left ih (ap i).le).trans_eq (by ring))
  let j := max B N
  have l : L j ≤ F j := Nat.le_of_dvd (fpos j) (Nat.dvd_lcm_right _ _)
  exact ⟨j,le_max_left _ _,(show (L j : ℝ) ≤ F j by exact_mod_cast l).trans (bound j (le_max_right _ _))⟩

private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ u v g : ℕ → ℕ, (∀ n, 0 < v n ∧ (u n).Coprime (v n) ∧
      (u n : ℝ) = v n * (∑' k : ℕ, (1:ℝ) / b (n+k))) ∧
      (∀ n, 0 < g n ∧ b n*u n = v n + g n*u (n+1) ∧ b n*v n = g n*v (n+1)) ∧
      Tendsto u atTop atTop ∧
      (∀ N, ∃ j ≥ N, u j + 1 < u (j+1)) ∧
      ∀ K N : ℕ, (∃ n ≥ N, u n + K < u (n+1)) ∨
        ∃ n ≥ N, ∃ p > K, p.Prime ∧ p ∣ v n ∧ ¬ p ∣ v (n+1) ∧ p ∣ b n ∧ p^2 ∣ g n := by
  obtain ⟨r,hr⟩ := not_not.mp (show ¬ ¬ ∃ r : ℚ, (r:ℝ) = ∑' n, (1:ℝ) / b n from rat)
  have hq : 0 < r.den := r.pos
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  let P (n : ℕ) := ∏ k ∈ Finset.range n, b k
  let D (n : ℕ) := r.den * P n
  have pt (n : ℕ) : 0 < T n := by
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    exact hs.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  have t0 : T 0 = (r.num:ℝ) / r.den := by simpa [T,Rat.cast_def] using hr.symm
  have dp (n : ℕ) : 0 < D n :=
    Nat.mul_pos hq (Finset.prod_pos fun i _ => hb i)
  have pd (i n : ℕ) (hi : i < n) : b i ∣ P n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  have ints (n : ℕ) : ∃ x : ℕ, (x:ℝ) = D n * T n := by
    obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := P) hb pd rt hq t0 n
    have e : (D n : ℝ)*T n = z := by unfold D; rw [Nat.cast_mul]; exact hz
    have zp : (0:ℝ) < z := e ▸ mul_pos (by exact_mod_cast dp n) (pt n)
    refine ⟨z.toNat,?_⟩
    rw [e]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast zp.le)
  choose X hx using ints
  have red (n : ℕ) : ∃ a c : ℕ, 0 < c ∧ a.Coprime c ∧ (a:ℝ) = c*T n := by
    let d := (X n).gcd (D n)
    have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (dp n)
    have ed : D n / d * d = D n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have ex : X n / d * d = X n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    refine ⟨X n/d,D n/d,?_,Nat.coprime_div_gcd_div_gcd hd,?_⟩
    · exact Nat.pos_of_mul_pos_right (show 0 < D n / d * d by rw [ed]; exact dp n)
    · apply mul_right_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
      rw [mul_right_comm _ (T n),← Nat.cast_mul,← Nat.cast_mul,ed,ex,hx]
  choose u v huv using red
  have uv (i : ℕ) := (huv i).2.2
  have vp (i : ℕ) := (huv i).1
  have cp (i : ℕ) := (huv i).2.1
  have cross (i : ℕ) : u i*(b i*v (i+1)) = v i*v (i+1) + v i*b i*u (i+1) := by
    suffices (u i:ℝ)*(b i*(v (i+1):ℝ)) = (v i:ℝ)*v (i+1) + (v i:ℝ)*b i*u (i+1) by
      exact_mod_cast this
    have pb : (0:ℝ) < b i := by exact_mod_cast hb i
    rw [uv,uv,rt i]
    field_simp
  choose g hg using fun i => Reduced263.transition (vp i) (hb i) (cp (i+1)) (cross i)
  have tail : Tendsto (fun n => A n * T n) atTop (𝓝 1) :=
    OMA263B.a_mul_T_tendsto_one b hb lim hsum
  have escape : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    have small := Metric.tendsto_nhds.mp (ratio b T inv tail) (1/((K:ℝ)+1)) (by positivity)
    filter_upwards [small,Prefix263.gap b T hb pt rt inv tail] with n hn gap
    rw [Real.dist_eq,lt_div_iff₀ (by positivity : (0:ℝ) < K+1)] at hn
    have bound := gap (v n) (vp n) (u n) (by simpa using (uv n).symm)
    push_cast at bound
    by_contra! h
    have lt : (u n:ℝ) < K := by exact_mod_cast h
    nlinarith [abs_nonneg ((b n:ℝ)*T (n+1)/T n - 1)]
  have small : ∀ᶠ j in atTop, g j * u (j+1) < 2 * u j ∧ 1 < v j := by
    filter_upwards [(ratio b T inv tail).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
      escape.eventually (eventually_ge_atTop 2),
      (tendsto_sum_nat_add (f := fun i : ℕ => (1:ℝ)/b i)).eventually
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with j hj uj tj
    have tj' : T j < 1 := by simpa [T,Nat.add_comm] using tj
    have vp' : (0:ℝ) < v j := by exact_mod_cast vp j
    have eq : (g j:ℝ)*u (j+1) = b j*(v j:ℝ)*T (j+1) := by
      rw [uv,← mul_assoc,← Nat.cast_mul,← (hg j).2.2,Nat.cast_mul]
    constructor
    · suffices (g j:ℝ)*u (j+1) < 2*u j by exact_mod_cast this
      rw [eq,uv]
      have r := (div_lt_iff₀ (pt j)).mp hj
      nlinarith [mul_lt_mul_of_pos_left r vp']
    · have h : (u j:ℝ) < v j := by rw [uv]; exact mul_lt_of_lt_one_right vp' tj'
      have : u j < v j := by exact_mod_cast h
      omega
  refine ⟨u,v,g,huv,hg,escape,Reduced263.two b u v g cp (fun n => (hg n).2.1)
    (fun n => (hg n).2.2) (fun n => (hg n).1) escape small,Reduced263.dichotomy b u v g cp vp
    (fun n => (hg n).2.1) (fun n => (hg n).2.2) (coprime_term b hb lim rat) escape⟩

#print axioms necessary
end ReducedSeries263

import SignedDivision
import ExitMass

/-! Only the positive Sylvester gaps at large last exits can supply
the required divergence. The remaining error has summable size. -/
namespace SignedExits263
open Filter Finset RecordSeries263 LastExit263 ReducedSeries263 Topology
  SylvesterBridge263 OMA.R_Erdos263_erdos_263_parts_i_R2

open Classical in
noncomputable def positive (b : ℕ → ℕ) (K : ℝ) (i : ℕ) : ℝ :=
  if last b i ∧ K < W b (i+1)-W b i then max 0 (gap b i : ℝ) / b (i+1) else 0

lemma ratio (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, (b i:ℝ)^2 < 2*b (i+1) := by
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have t := (inv.pow 2).mul (lim.comp (tendsto_add_atTop_nat 1))
  have ev := t.eventually (gt_mem_nhds (show (1:ℝ)^2*1 < 2 by norm_num))
  filter_upwards [ev] with i hi
  change ((b i:ℝ)/A i)^2*(A (i+1)/b (i+1)) < 2 at hi
  rw [ReducedSeries263.square,div_pow,div_mul_div_comm,mul_comm (A i ^ 2) (b (i+1):ℝ),mul_div_mul_right _ _ (pow_ne_zero 2 (ap i).ne')] at hi
  exact (div_lt_iff₀ (by exact_mod_cast hb (i+1) : (0:ℝ) < b (i+1))).mp hi

theorem bound (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (K : ℝ) (i : ℕ)
    (close : (b i:ℝ)^2 < 2*b (i+1)) :
    ExitMass263.mass b K i ≤ positive b K i + 2*(1/(b i:ℝ)) := by
  have bp : (0:ℝ) < b i := by exact_mod_cast hb i
  have np : (0:ℝ) < b (i+1) := by exact_mod_cast hb _
  have wp := ExitMass263.wp b hb i
  unfold ExitMass263.mass positive
  split_ifs
  · have size : (lcmB b (i+1):ℝ) ≤ lcmB b i*(b i:ℝ) := by
      have lp : 0 < lcmB b i := Nat.pos_of_ne_zero
        (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
      have d : lcmB b (i+1) ∣ lcmB b i*b i := by
        rw [Finance263.advance]
        exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos lp (hb _)) d
    have r : W b (i+1) ≤ (b i:ℝ)^2/b (i+1)*W b i := by
      unfold W
      calc
        _ ≤ (lcmB b i*(b i:ℝ))/b (i+1) := div_le_div_of_nonneg_right size np.le
        _ = _ := by field_simp
    have a : (b i:ℝ)/b (i+1) ≤ 2*(1/(b i:ℝ)) := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ np bp,← sq]
      exact close.le
    have d : (b i:ℝ)^2/b (i+1)-1 ≤ max 0 (gap b i:ℝ)/b (i+1) + (b i:ℝ)/b (i+1) := by
      rw [← add_div,sub_le_iff_le_add,div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne']
      have z := le_max_right (0:ℝ) (gap b i:ℝ)
      unfold gap at *
      push_cast at *
      linarith
    apply (div_le_iff₀ wp).mpr
    have z := mul_le_mul_of_nonneg_right (d.trans (add_le_add_right a _)) wp.le
    linarith
  positivity

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (small : ∃ K : ℝ, 1 ≤ K ∧ Summable (positive b K)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  obtain ⟨K,k,s⟩ := small
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hs : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  refine ExitMass263.irrational b hb lim ⟨K,k,?_⟩
  apply Summable.of_norm_bounded_eventually_nat (s.add (hs.mul_left 2))
  filter_upwards [ratio b hb lim] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg (ExitMass263.nonneg b hb K i)]
  exact bound b hb K i hi

#print axioms bound
#print axioms irrational
end SignedExits263

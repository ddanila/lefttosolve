import Mathlib

open scoped BigOperators
open MeasureTheory Set

namespace A335319

theorem finite_geometric_remainder {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (K : ℕ) :
    let truncated := ∑ j ∈ Finset.range K, ((1 - x) / 2)^j / 2
    0 ≤ 1 / (1 + x) - truncated ∧
      1 / (1 + x) - truncated ≤ (1 / 2 : ℝ)^K := by
  let r := (1 - x) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 / 2 := by dsimp [r]; linarith
  have hpos : 0 < 1 + x := by linarith
  have hsum : (∑ j ∈ Finset.range K, r^j / 2) * (1 + x) = 1 - r^K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      dsimp [r]
      ring
  change 0 ≤ 1 / (1 + x) - (∑ j ∈ Finset.range K, r^j / 2) ∧ _
  have heq : 1 / (1 + x) - (∑ j ∈ Finset.range K, r^j / 2) =
      r^K / (1 + x) := by
    apply (eq_div_iff hpos.ne').mpr
    rw [sub_mul, hsum, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  calc
    r^K ≤ (1 / 2 : ℝ)^K := pow_le_pow_left₀ hr hr₁ _
    _ ≤ (1 / 2 : ℝ)^K * (1 + x) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

theorem gamma_moment (s k : ℕ) :
    (∫ t : ℝ in Ioi 0, t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t)) =
      (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (s : ℝ) + 1) (r := ((k + 1 : ℕ) : ℝ)) (by positivity) (by positivity)
  have hg : Real.Gamma ((s : ℝ) + 1) = s.factorial := by
    exact_mod_cast Real.Gamma_nat_eq_factorial s
  rw [hg, add_sub_cancel_right] at h
  rw [← Nat.cast_add_one] at h
  simp only [Real.rpow_natCast, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm (s.factorial : ℝ)]
  simpa only [neg_mul] using h

end A335319

import OMAStatements.S_mo_197894

/-!
Comparison with @PythonProgrammer77, "The mean longest increasing subsequence
beyond the Tracy–Widom term", §1 (3) and §7. The two moment limits and the
two error estimates are assumptions. We use only the type of the question
(@strickvl). See the adjacent note for the independent checks.
-/

namespace LISComparison

open Asymptotics Filter OMA.S_mo_197894
open scoped Topology

private theorem scale_error (a b : ℝ) (hab : a < b) (e : ℕ → ℝ)
    (he : e =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-b))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * e n) atTop (𝓝 0) := by
  apply ((isBigO_refl (fun n : ℕ => (n : ℝ) ^ a) atTop).mul he).trans_tendsto
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n : ℝ) ^ (-(b - a)) = (n : ℝ) ^ a * (n : ℝ) ^ (-b)
  rw [← Real.rpow_add (by positivity : 0 < (n : ℝ))]
  congr 1
  ring

/-- Equation (3), with its remainder terms separated to avoid any
    differentiability assumption about a sequence or its errors. -/
theorem compare (m₁ m₂ : ℝ)
    (first : Tendsto (fun n : ℕ => average n (scaled n)) atTop (𝓝 m₁))
    (second : Tendsto (fun n : ℕ => average n (fun π => (scaled n π)^2)) atTop (𝓝 m₂))
    (level : (fun n : ℕ => mean n - (2 * Real.sqrt n + m₁ * scale n + 1/2 +
      (m₂/60) * (n : ℝ) ^ (-(1/6 : ℝ)))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(1/2 : ℝ))))
    (increment : (fun n : ℕ => mean (n+1) - mean n - ((Real.sqrt n)⁻¹ +
      (m₁/6) * (n : ℝ) ^ (-(5/6 : ℝ)) - (m₂/360) * (n : ℝ) ^ (-(7/6 : ℝ)))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(3/2 : ℝ)))) :
    type_of% @OMA.S_mo_197894.main := by
  refine ⟨m₁, m₂, first, second, ?_, ?_⟩
  · have h := (scale_error (1/6) (1/2) (by norm_num) _ level).add_const (m₂/60)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [scale]
    rw [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ))]
    have hp : (0 : ℝ) < (n : ℝ) ^ (1/6 : ℝ) := by positivity
    field_simp
    ring
  · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := ((scale_error (5/6) (3/2) (by norm_num) _ increment).sub
      (ht.const_mul (m₂/360))).add_const (m₁/6)
    rw [mul_zero, sub_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < (n : ℝ) := by positivity
    have one : (n : ℝ) ^ (5/6 : ℝ) * (n : ℝ) ^ (-(5/6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
    have low : (n : ℝ) ^ (5/6 : ℝ) * (n : ℝ) ^ (-(7/6 : ℝ)) =
        (n : ℝ) ^ (-(1/3 : ℝ)) := by
      rw [← Real.rpow_add hp]
      norm_num
    dsimp
    linear_combination -(m₁/6) * one + (m₂/360) * low

#print axioms compare

end LISComparison

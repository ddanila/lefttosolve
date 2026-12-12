import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace MO365240

/-- A nonnegative weighted sum of local approximants has uniformly bounded error.
The residual weight is zero where the partition sums to one. Elsewhere the
target can itself be bounded by the tolerance. -/
theorem norm_sub_weighted_sum_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ι → ℝ) (g : ι → E) (f : E) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (herr : ∀ i, w i ≠ 0 → ‖f - g i‖ ≤ ε)
    (hres : ∑ i, w i ≠ 1 → ‖f‖ ≤ ε) :
    ‖f - ∑ i, w i • g i‖ ≤ ε := by
  classical
  have hexpand :
      f - ∑ i, w i • g i = (1 - ∑ i, w i) • f + ∑ i, w i • (f - g i) := by
    let ev : ℝ →+ E :=
      { toFun := fun r => r • f
        map_zero' := zero_smul ℝ f
        map_add' := fun r s => add_smul r s f }
    have hsum : (∑ i, w i) • f = ∑ i, w i • f := map_sum ev _ _
    simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, hsum]
    abel
  have hterm (i : ι) : ‖w i • (f - g i)‖ ≤ w i * ε := by
    by_cases h : w i = 0
    · simp [h]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (herr i h) (hw i)
  have hrest : ‖(1 - ∑ i, w i) • f‖ ≤ (1 - ∑ i, w i) * ε := by
    by_cases h : ∑ i, w i = 1
    · simp [h]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
      exact mul_le_mul_of_nonneg_left (hres h) (sub_nonneg.mpr hs)
  rw [hexpand]
  calc
    _ ≤ ‖(1 - ∑ i, w i) • f‖ + ‖∑ i, w i • (f - g i)‖ := norm_add_le _ _
    _ ≤ (1 - ∑ i, w i) * ε + ∑ i, w i * ε :=
      add_le_add hrest ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i))
    _ = ε := by rw [← Finset.sum_mul, ← add_mul, sub_add_cancel, one_mul]

end MO365240

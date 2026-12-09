import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic

open Function
open scoped NNReal

namespace Mo252391

/-- A smooth bump on the complex chart has a global Lipschitz bound. -/
theorem bump_lipschitz {c : ℂ} (b : ContDiffBump c) :
    ∃ C : ℝ≥0, LipschitzWith C (b : ℂ → ℝ) := by
  have hc : Continuous (fderiv ℝ (b : ℂ → ℝ)) :=
    (b.contDiff (n := 2)).continuous_fderiv (by simp)
  have hk : HasCompactSupport (fderiv ℝ (b : ℂ → ℝ)) :=
    b.hasCompactSupport.mono' (support_fderiv_subset ℝ)
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hk.bddAbove_image hc.norm.continuousOn)
  refine ⟨⟨max C 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_fderiv_le
    ((b.contDiff (n := 2)).differentiable (by decide)) ?_⟩
  intro x
  change ‖fderiv ℝ (b : ℂ → ℝ) x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport (fderiv ℝ (b : ℂ → ℝ))
  · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

end Mo252391

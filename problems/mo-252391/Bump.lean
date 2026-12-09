import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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

/-- A displacement of the center with support inside the bump ball. -/
theorem exists_chart_homeomorph {c : ℂ} (b : ContDiffBump c) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) (e : ℂ → ℂ) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (e.symm : ℂ → ℂ) ∧ e c ≠ c ∧ ∀ x ∉ Metric.ball c b.rOut, e x = x := by
  obtain ⟨C, hC⟩ := bump_lipschitz b
  let t : ℝ := (2 * ((C : ℝ) + 1))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htC : t * (C : ℝ) ≤ (1 / 2 : ℝ) := by
    have hpos : 0 < 2 * ((C : ℝ) + 1) := by positivity
    change (2 * ((C : ℝ) + 1))⁻¹ * (C : ℝ) ≤ _
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hpos).2 (by linarith)
  let f (z : ℂ) : ℂ := z + (↑(t * b z) : ℂ)
  have hApprox : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)
      Set.univ (1 / 2) := by
    intro x _ y _
    have hnorm := (lipschitzWith_iff_norm_sub_le.mp hC) x y
    change ‖f x - f y - (x - y)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖
    have heq : f x - f y - (x - y) = (↑(t * (b x - b y)) : ℂ) := by
      simp only [f, mul_sub, Complex.ofReal_sub]
      abel
    rw [heq, Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_pos ht]
    push_cast
    calc
      t * |b x - b y| ≤ t * ((C : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hnorm ht.le
      _ = (t * (C : ℝ)) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htC (norm_nonneg _)
  let e := hApprox.toHomeomorph f (by right; norm_num)
  let g (z : ℂ) : ℂ := ↑(t * b z)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := contDiff_id.add hg
  have hgLip : LipschitzWith (1 / 2) g := by
    rw [show g = f - ⇑(ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) by
      funext z
      change g z = (z + g z) - z
      abel]
    simpa only [lipschitzOnWith_univ] using hApprox.lipschitzOnWith
  refine ⟨e, hf, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
      (hg.differentiable (by simp) x).hasFDerivAt
    have hSmall : ‖-(fderiv ℝ g x)‖ < 1 := by
      rw [norm_neg]
      have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hgLip
      exact h.trans_lt (by norm_num)
    let L := ContinuousLinearEquiv.ofUnit (Units.oneSub (-(fderiv ℝ g x)) hSmall)
    have hL : (L : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ g x := by
      change 1 - (-(fderiv ℝ g x)) = _
      rw [sub_neg_eq_add]
      rfl
    have hdf : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) x := by
      rw [hL]
      exact (hasFDerivAt_id x).add hdg
    exact e.toOpenPartialHomeomorph.contDiffAt_symm (by simp) hdf hf.contDiffAt
  · change c + (↑(t * b c) : ℂ) ≠ c
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), mul_one]
    simpa using ht.ne'
  · intro x hx
    change x + (↑(t * b x) : ℂ) = x
    have hb : b x = 0 := by
      apply notMem_support.mp
      rwa [b.support_eq]
    simp [hb]

end Mo252391

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace BrownianSquareTime

lemma residual_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) :
    IndepFun (fun ω => W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) (W t) P := by
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let first := ContinuousLinearMap.fst ℝ ℝ ℝ
  let second := ContinuousLinearMap.snd ℝ ℝ ℝ
  let transform := (first - c • second).prod second
  have joint := hW.isGaussianProcess.hasGaussianLaw_prodMk (s := s) (t := t)
  have gaussian : HasGaussianLaw (fun ω => (W s ω - c * W t ω, W t ω)) P := by
    simpa [transform, first, second, Function.comp_def, smul_eq_mul] using
      joint.map_of_measurable transform transform.continuous.measurable
  apply gaussian.indepFun_of_covariance_eq_zero
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [covariance_fun_sub_left, covariance_const_mul_left, hW.covariance_eval,
    hW.covariance_eval, min_self]
  · change ((min s t : ℝ≥0) : ℝ) - c * (t : ℝ) = 0
    dsimp [c]
    rw [div_mul_cancel₀ _ htReal, sub_self]
  all_goals
    first
    | exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    | exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul c

lemma residual_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) :
    (∫ ω, (W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) ^ 2 ∂P) =
      (s : ℝ) - ((min s t : ℝ≥0) : ℝ) ^ 2 / (t : ℝ) := by
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let residual : Ω → ℝ := fun ω => W s ω - c * W t ω
  change (∫ ω, residual ω ^ 2 ∂P) = _
  have hs := (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have htLp := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hct := htLp.const_mul c
  have hr : MemLp residual 2 P := hs.sub hct
  have hmean : (∫ ω, residual ω ∂P) = 0 := by
    change (∫ ω, W s ω - c * W t ω ∂P) = 0
    rw [integral_sub (hW.integrable_eval s) ((hW.integrable_eval t).const_mul c),
      integral_const_mul, hW.integral_eval, hW.integral_eval, mul_zero, sub_zero]
  have hvar := variance_eq_integral hr.aemeasurable
  rw [hmean] at hvar
  simp only [sub_zero] at hvar
  rw [← hvar, ← covariance_self hr.aemeasurable]
  change cov[fun ω => W s ω - c * W t ω, fun ω => W s ω - c * W t ω; P] = _
  rw [covariance_fun_sub_fun_sub hs hct hs hct, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right]
  simp only [hW.covariance_eval, min_self, min_comm t s]
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  dsimp [c]
  field_simp [htReal]
  ring

lemma weighted_residual_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, (W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) ^ 2 * g (W t ω) ∂P) =
      ((s : ℝ) - ((min s t : ℝ≥0) : ℝ) ^ 2 / (t : ℝ)) * ∫ ω, g (W t ω) ∂P := by
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let residual : Ω → ℝ := fun ω => W s ω - c * W t ω
  have hr : AEMeasurable residual P := by
    exact (hW.isGaussianProcess.hasGaussianLaw_eval s).aemeasurable.sub
      (aemeasurable_const.mul (hW.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable)
  have hx := (hW.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable
  have hind := (residual_independent hW s t ht).comp (measurable_id.pow_const 2) hg
  calc
    (∫ ω, residual ω ^ 2 * g (W t ω) ∂P) =
        (∫ ω, residual ω ^ 2 ∂P) * ∫ ω, g (W t ω) ∂P :=
      hind.integral_fun_mul_eq_mul_integral (hr.pow_const 2).aestronglyMeasurable
        (hg.comp_aemeasurable hx).aestronglyMeasurable
    _ = _ := congrArg (fun x : ℝ => x * ∫ ω, g (W t ω) ∂P)
      (residual_second_moment hW s t ht)

end BrownianSquareTime

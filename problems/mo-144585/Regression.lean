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

end BrownianSquareTime

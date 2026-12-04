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

lemma residual_second_moment_on_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) {A : Set ℝ} (hA : MeasurableSet A)
    (hevent : MeasurableSet (W t ⁻¹' A)) :
    (∫ ω in W t ⁻¹' A, (W s ω - ((min s t : ℝ≥0) : ℝ) / (t : ℝ) * W t ω) ^ 2 ∂P) =
      ((s : ℝ) - ((min s t : ℝ≥0) : ℝ) ^ 2 / (t : ℝ)) * P.real (W t ⁻¹' A) := by
  have hw := weighted_residual_second_moment hW s t ht
    (g := A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  have weight (ω : Ω) : A.indicator (fun _ => (1 : ℝ)) (W t ω) =
      (W t ⁻¹' A).indicator (fun _ => 1) ω := by
    by_cases h : W t ω ∈ A <;> simp [h]
  simp_rw [weight] at hw
  simp only [integral_indicator_const (1 : ℝ) hevent, smul_eq_mul, mul_one] at hw
  rw [← integral_indicator hevent]
  convert hw using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    by_cases h : W t ω ∈ A <;> simp [h]

lemma second_moment_on_event_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (ht : t ≠ 0) {A : Set ℝ} (hA : MeasurableSet A)
    (hevent : MeasurableSet (W t ⁻¹' A)) (hsA : ∀ x ∈ A, (s : ℝ) ≤ x ^ 2) :
    (∫ ω in W t ⁻¹' A, W s ω ^ 2 ∂P) ≤ 4 * ∫ ω in W t ⁻¹' A, W t ω ^ 2 ∂P := by
  let E := W t ⁻¹' A
  let c : ℝ := ((min s t : ℝ≥0) : ℝ) / (t : ℝ)
  let residual : Ω → ℝ := fun ω => W s ω - c * W t ω
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht : 0 < t)
  have hc0 : 0 ≤ c := div_nonneg (by positivity) htpos.le
  have hc1 : c ≤ 1 := (div_le_one htpos).mpr (by exact_mod_cast min_le_right s t)
  have hWs := (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hWt := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hr : MemLp residual 2 P := hWs.sub (hWt.const_mul c)
  have hbound (ω : Ω) : W s ω ^ 2 ≤ 2 * W t ω ^ 2 + 2 * residual ω ^ 2 := by
    have hcSq : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
    have hx : (c * W t ω) ^ 2 ≤ W t ω ^ 2 := by
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hcSq (sq_nonneg (W t ω))
    dsimp [residual]
    nlinarith [sq_nonneg (W s ω - 2 * (c * W t ω))]
  have hres : (∫ ω in E, residual ω ^ 2 ∂P) ≤ (s : ℝ) * P.real E := by
    rw [residual_second_moment_on_event hW s t ht hA hevent]
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (div_nonneg (sq_nonneg _) htpos.le)) ENNReal.toReal_nonneg
  have hconst : (s : ℝ) * P.real E ≤ ∫ ω in E, W t ω ^ 2 ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hWt.integrable_sq.integrableOn hevent
      (fun ω hω => hsA (W t ω) hω)
  change (∫ ω in E, W s ω ^ 2 ∂P) ≤ 4 * ∫ ω in E, W t ω ^ 2 ∂P
  calc
    _ ≤ ∫ ω in E, 2 * W t ω ^ 2 + 2 * residual ω ^ 2 ∂P := by
      exact integral_mono hWs.integrable_sq.integrableOn
        ((hWt.integrable_sq.const_mul 2).add (hr.integrable_sq.const_mul 2)).integrableOn hbound
    _ = 2 * (∫ ω in E, W t ω ^ 2 ∂P) + 2 * ∫ ω in E, residual ω ^ 2 ∂P := by
      rw [integral_add, integral_const_mul, integral_const_mul]
      · exact (hWt.integrable_sq.const_mul 2).integrableOn
      · exact (hr.integrable_sq.const_mul 2).integrableOn
    _ ≤ _ := by linarith [hres.trans hconst]

end BrownianSquareTime

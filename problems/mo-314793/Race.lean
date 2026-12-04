import Mathlib
import OMAStatements.S_mo_314793
import MO314793.Mixture
import MO314793.Binomial
import MO314793.Series
import MO314793.Semicircle

namespace MO314793

open MeasureTheory Set Real OMA.S_mo_314793

private noncomputable def ahead (t u : ℝ) : ℝ := (Ioi t).indicator (fun _ => 1) u

private theorem ahead_measurable : Measurable (Function.uncurry ahead) := by
  change Measurable ({z : ℝ × ℝ | z.1 < z.2}.indicator (fun _ => (1 : ℝ)))
  exact measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)

private theorem norm_ahead_le_one (t u : ℝ) : ‖ahead t u‖ ≤ 1 := by
  by_cases h : u ∈ Ioi t <;> simp [ahead, h]

noncomputable def raceTail (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ u, ahead t u ∂μ

theorem raceTail_measurable (μ : Measure ℝ) [SFinite μ] : Measurable (raceTail μ) :=
  ahead_measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_raceTail_le_one {μ : Measure ℝ} (hμ : μ univ = 1) (t : ℝ) :
    ‖raceTail μ t‖ ≤ 1 := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  calc
    _ ≤ 1 * μ.real univ := norm_integral_le_of_norm_le_const (ae_of_all μ (norm_ahead_le_one t))
    _ = _ := by simp [measureReal_def, hμ]

theorem erlangTerm_raceTail {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) (j : ℕ) :
    raceTail (erlangTerm p 1 j) t = hitMass p j * erlangTail (2 * j) t := by
  rw [raceTail, integral_erlangTerm hp hp1 zero_lt_one, erlangTail_eq_integral _ ht.le]
  congr 1
  have he (u : ℝ) : erlangDensity (2 * j) 1 u * ahead t u =
      (Ioi t).indicator (erlangDensity (2 * j) 1) u := by
    by_cases h : u ∈ Ioi t <;> simp [ahead, h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht.le)]

theorem raceTail_erlangMixture {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (t : ℝ) :
    HasSum (fun j => raceTail (erlangTerm p 1 j) t) (raceTail (erlangMixture p 1) t) := by
  have : IsFiniteMeasure (erlangMixture p 1) :=
    ⟨by rw [erlangMixture_univ hp hp1 zero_lt_one]; exact ENNReal.one_lt_top⟩
  apply hasSum_integral_measure
  change Integrable (ahead t) (erlangMixture p 1)
  exact Integrable.of_bound (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
    1 (ae_of_all _ (norm_ahead_le_one t))

theorem winProbability_eq_raceIntegral {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hv : 0 < v) :
    winProbability p v = ∫ t, raceTail (erlangMixture p 1) t ∂erlangMixture p v := by
  have : IsFiniteMeasure (erlangMixture p 1) :=
    ⟨by rw [erlangMixture_univ hp hp1 zero_lt_one]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (erlangMixture p v) :=
    ⟨by rw [erlangMixture_univ hp hp1 hv]; exact ENNReal.one_lt_top⟩
  have h0 : 0 ≤ p := by linarith
  have hi : Integrable (raceTail (erlangMixture p 1)) (erlangMixture p v) :=
    Integrable.of_bound (raceTail_measurable _).aestronglyMeasurable 1
      (ae_of_all _ (norm_raceTail_le_one (erlangMixture_univ hp hp1 zero_lt_one)))
  rw [winProbability, erlangMixture, integral_sum_measure hi]
  apply tsum_congr
  intro i
  have : IsFiniteMeasure (erlangTerm p v i) :=
    ⟨by rw [erlangTerm_univ h0 hp1 hv]; exact ENNReal.ofReal_lt_top⟩
  have hj (j : ℕ) : AEStronglyMeasurable (raceTail (erlangTerm p 1 j)) (erlangTerm p v i) := by
    have : IsFiniteMeasure (erlangTerm p 1 j) :=
      ⟨by rw [erlangTerm_univ h0 hp1 zero_lt_one]; exact ENNReal.ofReal_lt_top⟩
    exact (raceTail_measurable _).aestronglyMeasurable
  have hbound (j : ℕ) (t : ℝ) : ‖raceTail (erlangTerm p 1 j) t‖ ≤ hitMass p j := by
    have : IsFiniteMeasure (erlangTerm p 1 j) :=
      ⟨by rw [erlangTerm_univ h0 hp1 zero_lt_one]; exact ENNReal.ofReal_lt_top⟩
    calc
      _ ≤ 1 * (erlangTerm p 1 j).real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all (erlangTerm p 1 j) (norm_ahead_le_one t))
      _ = _ := by rw [measureReal_def, erlangTerm_univ h0 hp1 zero_lt_one,
        ENNReal.toReal_ofReal (hitMass_nonneg h0 hp1 j), one_mul]
  have hswap := hasSum_integral_of_dominated_convergence (μ := erlangTerm p v i)
    (fun j (_ : ℝ) => hitMass p j) hj (fun j => ae_of_all _ (hbound j))
    (ae_of_all _ fun _ => summable_hitMass hp hp1)
    (integrable_const (∑' j, hitMass p j))
    (ae_of_all _ (raceTail_erlangMixture hp hp1))
  rw [← hswap.tsum_eq]
  apply tsum_congr
  intro j
  rw [integral_erlangTerm h0 hp1 hv, winsGivenCounts_eq_integral hv]
  have he : (∫ t in Ioi (0 : ℝ), erlangDensity (2 * i) v t * raceTail (erlangTerm p 1 j) t) =
      ∫ t in Ioi (0 : ℝ), hitMass p j * (erlangDensity (2 * i) v t * erlangTail (2 * j) t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [erlangTerm_raceTail h0 hp1 ht]
    ring
  rw [he, integral_const_mul]
  ring

private theorem standardExponential_tail {t : ℝ} (ht : 0 ≤ t) :
    raceTail standardExponential t = exp (-t) := by
  rw [raceTail, standardExponential, integral_densityOn (erlangDensity_continuous _ _).measurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu => erlangDensity_nonneg _ zero_le_one hu.le)]
  have he (u : ℝ) : erlangDensity 0 1 u * ahead t u =
      (Ioi t).indicator (erlangDensity 0 1) u := by
    by_cases h : u ∈ Ioi t <;> simp [ahead, h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht),
    ← erlangTail_eq_integral 0 ht]
  simp [erlangTail]

theorem raceTail_exponentialMixture {p t : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    raceTail (exponentialMixture p 1) t = ∫ x, exp (-(x * t)) ∂rateMeasure p := by
  have : IsFiniteMeasure standardExponential :=
    ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have hm : Measurable (ahead t) := measurable_const.indicator measurableSet_Ioi
  let f (z : ℝ × ℝ) := ahead t (scaledClock 1 z)
  have hi : Integrable f ((rateMeasure p).prod standardExponential) :=
    Integrable.of_bound (hm.comp (scaledClock_measurable 1)).aestronglyMeasurable 1
      (ae_of_all _ fun z => norm_ahead_le_one t (scaledClock 1 z))
  rw [raceTail, exponentialMixture,
    integral_map (scaledClock_measurable 1).aemeasurable hm.aestronglyMeasurable]
  change (∫ z, f z ∂(rateMeasure p).prod standardExponential) = _
  rw [integral_prod f hi]
  apply integral_congr_ae
  filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
  have he (u : ℝ) : f (x, u) = ahead (x * t) u := by
    have H : u / x ∈ Ioi t ↔ u ∈ Ioi (x * t) := by
      change t < u / x ↔ x * t < u
      rw [lt_div_iff₀ hx, mul_comm t x]
    simp only [f, scaledClock, one_mul, ahead, indicator, H]
  simp_rw [he]
  exact standardExponential_tail (mul_nonneg hx.le ht)

theorem winProbability_eq_rateIntegral {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    winProbability p v = ∫ x,
      (1 + x / v - sqrt ((1 + x / v) ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) ∂rateMeasure p := by
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (exponentialMixture p v) :=
    ⟨by rw [exponentialMixture_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have ht : ∀ᵐ t ∂exponentialMixture p v, t ∈ Ioi (0 : ℝ) := by
    nth_rw 1 [← exponentialMixture_restrict hp hp1 hv]
    exact ae_restrict_mem measurableSet_Ioi
  rw [winProbability_eq_raceIntegral hp hp1.le hv, erlangMixture_eq_exponentialMixture hp hp1 hv,
    erlangMixture_eq_exponentialMixture hp hp1 zero_lt_one]
  calc
    _ = ∫ t, ∫ x, exp (-(x * t)) ∂rateMeasure p ∂exponentialMixture p v := by
      apply integral_congr_ae
      filter_upwards [ht] with t ht
      exact raceTail_exponentialMixture hp hp1 ht.le
    _ = ∫ x, ∫ t, exp (-(x * t)) ∂exponentialMixture p v ∂rateMeasure p := by
      apply integral_integral_swap
      have hm : Measurable (fun z : ℝ × ℝ => exp (-(z.2 * z.1))) := by fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      apply (Measure.ae_prod_iff_ae_ae (hm.norm measurableSet_Iic)).mpr
      filter_upwards [ht] with t ht
      filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
      rw [mem_Iic, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hx.le ht.le)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
      exact exponentialMixture_laplace hp hp1 hv hx.le

theorem rateMeasure_firstMoment {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    (∫ x, x ∂rateMeasure p) = p := by
  have hr : 0 ≤ rateRadius p := by unfold rateRadius; positivity
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hrsq : rateRadius p ^ 2 = 4 * p * (1 - p) := by
    unfold rateRadius
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  rw [rateMeasure, integral_densityOn (by unfold rateDensity; fun_prop)]
  · unfold rateInterval
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
      1 - rateRadius p ≤ 1 + rateRadius p)]
    calc
      _ = ∫ x in 1 - rateRadius p..1 + rateRadius p,
          (2 * π * (1 - p))⁻¹ * sqrt (rateRadius p ^ 2 - (x - 1) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith : 1 - rateRadius p ≤ 1 + rateRadius p)] at hx
        have hx0 := rateInterval_pos hp hp1.le hx
        unfold rateDensity
        field_simp [hx0.ne', pi_ne_zero, hq.ne']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, shifted_semicircle_integral hr, hrsq]
        field_simp [pi_ne_zero, hq.ne']; ring
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
    have := rateInterval_pos hp hp1.le hx
    unfold rateDensity
    positivity

private theorem rateMeasure_integrable_continuous {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (rateMeasure p) := by
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have hK : IsCompact (rateInterval p) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  have hmem : ∀ᵐ x ∂rateMeasure p, x ∈ rateInterval p :=
    densityOn_compl (s := rateInterval p) measurableSet_Icc _
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable C ?_
  filter_upwards [hmem] with x hx
  exact hC ⟨x, hx, rfl⟩

theorem winProbability_eq_sqrtIntegral {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    winProbability p v = (1 + p / v) / (2 * (1 - p)) -
      (∫ x, sqrt ((1 + x / v) ^ 2 - 4 * p * (1 - p)) ∂rateMeasure p) / (2 * (1 - p)) := by
  have hi := rateMeasure_integrable_continuous hp hp1
    (f := fun x => 1 + x / v) (by fun_prop)
  have hs := rateMeasure_integrable_continuous hp hp1
    (f := fun x => sqrt ((1 + x / v) ^ 2 - 4 * p * (1 - p))) (by fun_prop)
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have hx := rateMeasure_integrable_continuous hp hp1 (f := fun x => x) continuous_id
  rw [winProbability_eq_rateIntegral hp hp1 hv, integral_div, integral_sub hi hs]
  have hlin : (∫ x, (1 + x / v) ∂rateMeasure p) = 1 + p / v := by
    rw [integral_add (integrable_const (1 : ℝ)) (hx.div_const v), integral_const, integral_div]
    simp [measureReal_def, rateMeasure_univ hp hp1, rateMeasure_firstMoment hp hp1]
  rw [hlin, sub_div]

end MO314793

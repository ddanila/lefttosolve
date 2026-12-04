import Mathlib
import OMAStatements.S_mo_314793
import MO314793.Binomial
import MO314793.Series
import MO314793.Semicircle
import MO314793.Laplace

namespace MO314793

open MeasureTheory Set Real OMA.S_mo_314793

noncomputable def densityOn (s : Set ℝ) (d : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun t => ENNReal.ofReal (d t))

theorem densityOn_apply_univ {s : Set ℝ} {d : ℝ → ℝ}
    (hi : IntegrableOn d s) (hn : 0 ≤ᵐ[volume.restrict s] d) :
    densityOn s d univ = ENNReal.ofReal (∫ t in s, d t) := by
  rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi hn]

theorem integral_densityOn {s : Set ℝ} {d : ℝ → ℝ}
    (hm : Measurable d) (hn : 0 ≤ᵐ[volume.restrict s] d) (f : ℝ → ℝ) :
    (∫ t, f t ∂densityOn s d) = ∫ t in s, d t * f t := by
  rw [densityOn, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  rw [Pi.zero_apply] at ht
  rw [ENNReal.toReal_ofReal ht, smul_eq_mul]

theorem densityOn_compl {s : Set ℝ} (hs : MeasurableSet s) (d : ℝ → ℝ) :
    densityOn s d sᶜ = 0 := by
  rw [densityOn, withDensity_apply _ hs.compl, Measure.restrict_restrict hs.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

theorem erlangDensity_nonneg (a : ℕ) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    0 ≤ erlangDensity a v t := by
  unfold erlangDensity
  positivity

theorem erlangDensity_continuous (a : ℕ) (v : ℝ) : Continuous (erlangDensity a v) := by
  unfold erlangDensity
  fun_prop

theorem erlangDensity_integrableOn (a : ℕ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (erlangDensity a v) (Ioi 0) :=
  (integrableOn_pow_exp_neg_mul a hv).const_mul _

noncomputable def erlangTerm (p v : ℝ) (i : ℕ) : Measure ℝ :=
  densityOn (Ioi 0) (fun t => hitMass p i * erlangDensity (2 * i) v t)

noncomputable def erlangMixture (p v : ℝ) : Measure ℝ :=
  Measure.sum (erlangTerm p v)

theorem erlangTerm_univ {p v : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 < v) (i : ℕ) :
    erlangTerm p v i univ = ENNReal.ofReal (hitMass p i) := by
  rw [erlangTerm, densityOn_apply_univ ((erlangDensity_integrableOn _ hv).const_mul _),
    integral_const_mul, integral_erlangDensity hv, mul_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (hitMass_nonneg hp hp1 i) (erlangDensity_nonneg _ hv.le ht.le)

theorem erlangMixture_univ {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hv : 0 < v) :
    erlangMixture p v univ = 1 := by
  rw [erlangMixture, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [erlangTerm_univ (by linarith : 0 ≤ p) hp1 hv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (hitMass_nonneg (by linarith) hp1)
    (summable_hitMass hp hp1), tsum_hitMass hp hp1, ENNReal.ofReal_one]

theorem erlangMixture_restrict (p v : ℝ) :
    (erlangMixture p v).restrict (Ioi 0) = erlangMixture p v := by
  apply Measure.restrict_eq_self_of_ae_mem
  change erlangMixture p v (Ioi 0)ᶜ = 0
  rw [erlangMixture, Measure.sum_apply _ measurableSet_Ioi.compl]
  simp only [erlangTerm, densityOn_compl measurableSet_Ioi, tsum_zero]

theorem integral_erlangTerm {p v : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 < v)
    (i : ℕ) (f : ℝ → ℝ) :
    (∫ t, f t ∂erlangTerm p v i) = hitMass p i * ∫ t in Ioi 0, erlangDensity (2 * i) v t * f t := by
  rw [erlangTerm, integral_densityOn ((erlangDensity_continuous _ _).const_mul _).measurable,
    ← integral_const_mul]
  · simp only [mul_assoc]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (hitMass_nonneg hp hp1 i) (erlangDensity_nonneg _ hv.le ht.le)

theorem erlangMixture_laplace {p v s : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hv : 0 < v) (hs : 0 ≤ s) :
    (∫ t, exp (-(s * t)) ∂erlangMixture p v) =
      let y := 1 + s / v
      (y - sqrt (y ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  have : IsFiniteMeasure (erlangMixture p v) := ⟨by rw [erlangMixture_univ hp hp1.le hv]; exact ENNReal.one_lt_top⟩
  have hi : Integrable (fun t : ℝ => exp (-(s * t))) (erlangMixture p v) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    have ht : ∀ᵐ t ∂erlangMixture p v, t ∈ Ioi (0 : ℝ) := by
      nth_rw 1 [← erlangMixture_restrict p v]
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [ht] with t ht
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs ht.le)
  rw [erlangMixture, integral_sum_measure hi]
  simp_rw [integral_erlangTerm (by linarith : 0 ≤ p) hp1.le hv, integral_erlangDensity_exp hv hs]
  have he : v / (v + s) = (1 + s / v)⁻¹ := by
    have hvs : v + s ≠ 0 := by linarith
    field_simp [hv.ne', hvs]
  rw [he, hitMass_laplace hp hp1 (by linarith [div_nonneg hs hv.le] : 1 ≤ 1 + s / v)]

noncomputable def rateRadius (p : ℝ) : ℝ := 2 * sqrt (p * (1 - p))

noncomputable def rateInterval (p : ℝ) : Set ℝ := Icc (1 - rateRadius p) (1 + rateRadius p)

noncomputable def rateDensity (p x : ℝ) : ℝ :=
  (sqrt (rateRadius p ^ 2 - (x - 1) ^ 2) / (2 * π * (1 - p))) / x

noncomputable def rateMeasure (p : ℝ) : Measure ℝ :=
  densityOn (rateInterval p) (rateDensity p)

theorem rateInterval_pos {p x : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hx : x ∈ rateInterval p) :
    0 < x := by
  have hr : rateRadius p < 1 := semicircle_rateRadius_lt_one hp hp1
  exact (sub_pos.mpr hr).trans_le hx.1

theorem rateMeasure_univ {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    rateMeasure p univ = 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hc : ContinuousOn (rateDensity p) (rateInterval p) := by
    unfold rateDensity
    refine ContinuousOn.div (by fun_prop) continuous_id.continuousOn fun x hx =>
      (rateInterval_pos hp hp1.le hx).ne'
  have hn : 0 ≤ᵐ[volume.restrict (rateInterval p)] rateDensity p :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
      have := rateInterval_pos hp hp1.le hx
      unfold rateDensity
      positivity
  have hr : 0 ≤ rateRadius p := by unfold rateRadius; positivity
  rw [rateMeasure, densityOn_apply_univ (hc.integrableOn_compact (show IsCompact (rateInterval p) from isCompact_Icc)) hn]
  unfold rateInterval
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
    1 - rateRadius p ≤ 1 + rateRadius p)]
  change ENNReal.ofReal _ = 1
  rw [show (∫ x in 1 - rateRadius p..1 + rateRadius p, rateDensity p x) = 1 from
    rateDensity_mixing_mass hp hp1, ENNReal.ofReal_one]

theorem ae_rateMeasure_pos {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂rateMeasure p, 0 < x := by
  have h : ∀ᵐ x ∂rateMeasure p, x ∈ rateInterval p :=
    densityOn_compl (s := rateInterval p) measurableSet_Icc _
  exact h.mono fun _ hx => rateInterval_pos hp hp1 hx

noncomputable def standardExponential : Measure ℝ :=
  densityOn (Ioi 0) (erlangDensity 0 1)

theorem standardExponential_univ : standardExponential univ = 1 := by
  rw [standardExponential, densityOn_apply_univ (erlangDensity_integrableOn 0 zero_lt_one),
    integral_erlangDensity zero_lt_one, ENNReal.ofReal_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx =>
    erlangDensity_nonneg _ zero_le_one hx.le

theorem ae_standardExponential_pos : ∀ᵐ t ∂standardExponential, 0 < t :=
  densityOn_compl (s := Ioi 0) measurableSet_Ioi _

noncomputable def scaledClock (v : ℝ) (z : ℝ × ℝ) : ℝ := z.2 / (v * z.1)

theorem scaledClock_measurable (v : ℝ) : Measurable (scaledClock v) := by
  unfold scaledClock
  fun_prop

noncomputable def exponentialMixture (p v : ℝ) : Measure ℝ :=
  (rateMeasure p |>.prod standardExponential).map (scaledClock v)

theorem exponentialMixture_univ {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    exponentialMixture p v univ = 1 := by
  have : IsFiniteMeasure standardExponential := ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  rw [exponentialMixture, Measure.map_apply (scaledClock_measurable v) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, rateMeasure_univ hp hp1, standardExponential_univ, one_mul]

theorem ae_scaledClock_pos {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    ∀ᵐ z ∂(rateMeasure p).prod standardExponential, 0 < scaledClock v z := by
  have : IsFiniteMeasure standardExponential := ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  apply (Measure.ae_prod_iff_ae_ae ((scaledClock_measurable v) measurableSet_Ioi)).mpr
  filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
  filter_upwards [ae_standardExponential_pos] with t ht
  exact div_pos ht (mul_pos hv hx)

theorem exponentialMixture_restrict {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    (exponentialMixture p v).restrict (Ioi 0) = exponentialMixture p v := by
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ x ∂exponentialMixture p v, 0 < x
  rw [exponentialMixture, ae_map_iff (scaledClock_measurable v).aemeasurable measurableSet_Ioi]
  exact ae_scaledClock_pos hp hp1 hv

theorem exponentialMixture_laplace {p v s : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hv : 0 < v) (hs : 0 ≤ s) :
    (∫ t, exp (-(s * t)) ∂exponentialMixture p v) =
      let y := 1 + s / v
      (y - sqrt (y ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  have : IsFiniteMeasure standardExponential := ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (rateMeasure p) := ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  let f (z : ℝ × ℝ) := exp (-(s * scaledClock v z))
  have hm : Measurable f := continuous_exp.measurable.comp
    (((measurable_const.mul (scaledClock_measurable v))).neg)
  have hi : Integrable f ((rateMeasure p).prod standardExponential) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_scaledClock_pos hp hp1 hv] with z hz
    rw [show f z = exp (-(s * scaledClock v z)) by rfl, Real.norm_of_nonneg (exp_pos _).le,
      exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs hz.le)
  have hone (x : ℝ) (hx : 0 < x) :
      (∫ t, f (x, t) ∂standardExponential) = x / (x + s / v) := by
    have hvx := mul_pos hv hx
    have hsx := div_nonneg hs hvx.le
    rw [standardExponential, integral_densityOn (erlangDensity_continuous _ _).measurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => erlangDensity_nonneg _ zero_le_one ht.le)]
    simp only [f, scaledClock]
    simp_rw [show ∀ t : ℝ, s * (t / (v * x)) = (s / (v * x)) * t by intro t; ring]
    rw [integral_erlangDensity_exp zero_lt_one hsx, Nat.zero_add, pow_one]
    have h1 : 0 < 1 + s / (v * x) := by linarith
    have h2 : 0 < x + s / v := by linarith [div_nonneg hs hv.le]
    field_simp [hv.ne', hx.ne', h1.ne', h2.ne']
  rw [exponentialMixture, integral_map (scaledClock_measurable v).aemeasurable
    (by fun_prop : Continuous (fun t : ℝ => exp (-(s * t)))).measurable.aestronglyMeasurable]
  change (∫ z, f z ∂(rateMeasure p).prod standardExponential) = _
  rw [integral_prod f hi]
  have he : (∫ x, ∫ t, f (x, t) ∂standardExponential ∂rateMeasure p) =
      ∫ x, x / (x + s / v) ∂rateMeasure p := by
    apply integral_congr_ae
    filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
    exact hone x hx
  rw [he, rateMeasure, integral_densityOn (by unfold rateDensity; fun_prop)]
  · have hr : 0 ≤ rateRadius p := by unfold rateRadius; positivity
    rw [show rateInterval p = Icc (1 - rateRadius p) (1 + rateRadius p) from rfl,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
        1 - rateRadius p ≤ 1 + rateRadius p)]
    refine Eq.trans (intervalIntegral.integral_congr ?_) (rateDensity_stieltjes hp hp1 (div_nonneg hs hv.le))
    intro x hx
    rw [uIcc_of_le (by linarith : 1 - rateRadius p ≤ 1 + rateRadius p)] at hx
    have hx0 := rateInterval_pos hp hp1.le hx
    have hxv : 0 < x + s / v := by linarith [div_nonneg hs hv.le]
    unfold rateDensity
    field_simp [hx0.ne', hxv.ne', hv.ne']
    simp only [rateRadius, mul_pow]
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
    have := rateInterval_pos hp hp1.le hx
    have : 0 < 1 - p := sub_pos.mpr hp1
    unfold rateDensity
    positivity

theorem erlangMixture_eq_exponentialMixture {p v : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    erlangMixture p v = exponentialMixture p v := by
  have : IsFiniteMeasure (erlangMixture p v) := ⟨by rw [erlangMixture_univ hp hp1.le hv]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (exponentialMixture p v) := ⟨by rw [exponentialMixture_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have h := restrict_Ioi_eq_of_laplace_nat (μ := erlangMixture p v) (ν := exponentialMixture p v)
    (fun n => by
      rw [erlangMixture_restrict, exponentialMixture_restrict hp hp1 hv,
        erlangMixture_laplace hp hp1 hv (Nat.cast_nonneg n),
        exponentialMixture_laplace hp hp1 hv (Nat.cast_nonneg n)])
  simpa only [erlangMixture_restrict, exponentialMixture_restrict hp hp1 hv] using h

end MO314793

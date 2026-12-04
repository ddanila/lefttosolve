import OMAStatements.S_mo_278928

namespace MO278928

open MeasureTheory Set OMA.S_mo_278928
open scoped ENNReal

noncomputable def model (x : ℝ) : ℂ := (x / (1 + x^2) : ℝ)

noncomputable def remainder (β : ℝ → ℝ) (x : ℝ) : ℂ :=
  cutoffReciprocal β x - model x

theorem continuous_model : Continuous model := by
  unfold model
  exact Complex.continuous_ofReal.comp
    (continuous_id.div (by fun_prop) fun _ => by positivity)

theorem continuous_cutoff {β : ℝ → ℝ} (hβ : Continuous β)
    (hzero : ∃ δ > 0, ∀ x : ℝ, |x| < δ → β x = 1) :
    Continuous (cutoffReciprocal β) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨δ, hδ, h⟩ := hzero
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    simp [cutoffReciprocal, h y hy]
  · exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.sub hβ.continuousAt).div continuousAt_id hx)

theorem model_memLp : MemLp model 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm continuous_model.aestronglyMeasurable).mpr
  apply Integrable.mono' integrable_inv_one_add_sq
    ((continuous_model.norm.pow 2).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    have hp : 0 < 1+x^2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖model x‖^2 ≤ _
    simp only [model, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp]
    nlinarith [sq_nonneg x]

theorem remainder_integrable {β : ℝ → ℝ} (hβ : Continuous β)
    (hs : ∀ x ∉ Icc (-1 : ℝ) 1, β x = 0)
    (hzero : ∃ δ > 0, ∀ x : ℝ, |x| < δ → β x = 1) :
    Integrable (remainder β) ∧ MemLp (remainder β) 2 volume := by
  have hc : Continuous (remainder β) := (continuous_cutoff hβ hzero).sub continuous_model
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hc.continuousOn
  let K := max 1 (2*M)
  have hk : 1 ≤ K := le_max_left _ _
  have hb (x : ℝ) : ‖remainder β x‖ ≤ K * (1+x^2)⁻¹ := by
    have hp : 0 < 1+x^2 := by positivity
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
      have hleft : 0 ≤ 1+x := by linarith [hx.1]
      have hright : 0 ≤ 1-x := by linarith [hx.2]
      have hxs : x^2 ≤ 1 := by nlinarith [mul_nonneg hleft hright]
      rw [← div_eq_mul_inv, le_div_iff₀ hp]
      calc
        ‖remainder β x‖ * (1+x^2) ≤ M * (1+x^2) :=
          mul_le_mul_of_nonneg_right (hM x hx) hp.le
        _ ≤ 2*M := by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hxs)]
        _ ≤ K := le_max_right _ _
    · have hx' : 1 ≤ |x| := by
        by_contra! h
        exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
      have hxn : x ≠ 0 := by intro h; norm_num [h] at hx'
      have he : remainder β x = ((1/(x*(1+x^2)) : ℝ) : ℂ) := by
        unfold remainder cutoffReciprocal model
        rw [hs x hx, sub_zero, ← Complex.ofReal_sub]
        congr 1
        field_simp; ring
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_mul,
        abs_of_pos hp, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) hp).mpr
      have hmul : 1+x^2 ≤ |x| * (1+x^2) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx' hp.le
      exact mul_le_mul hk hmul (hp.le) (zero_le_one.trans hk)
  have hr : Integrable (remainder β) :=
    (integrable_inv_one_add_sq.const_mul K).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hr, ?_⟩
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (integrable_inv_one_add_sq.const_mul (K^2)).mono'
    ((hc.norm.pow 2).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    have hp : 0 < 1+x^2 := by positivity
    change ‖‖remainder β x‖^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖remainder β x‖)]
    calc
      ‖remainder β x‖^2 ≤ (K * (1+x^2)⁻¹)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
      _ = K^2 * ((1+x^2)⁻¹)^2 := mul_pow _ _ _
      _ ≤ K^2 * (1+x^2)⁻¹ := by
        have hle : (1+x^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hle)]) (sq_nonneg _)

theorem cutoff_memLp {β : ℝ → ℝ} (hβ : Continuous β)
    (hs : ∀ x ∉ Icc (-1 : ℝ) 1, β x = 0)
    (hzero : ∃ δ > 0, ∀ x : ℝ, |x| < δ → β x = 1) :
    MemLp (cutoffReciprocal β) 2 volume := by
  have h := (remainder_integrable hβ hs hzero).2.add model_memLp
  have he : remainder β + model = cutoffReciprocal β := by
    funext x
    exact sub_add_cancel _ _
  rwa [he] at h

end MO278928

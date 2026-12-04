import OMAStatements.S_mo_278928

namespace MO278928

open MeasureTheory Set OMA.S_mo_278928
open scoped ENNReal FourierTransform ContDiff

private theorem fourier_model_ae :
    ((𝓕 (model_memLp.toLp model) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] spectrum := by
  have he : (𝓕⁻ (spectrum_memLp.toLp spectrum) : Lp ℂ 2 volume) = model_memLp.toLp model := by
    apply Lp.ext
    have hh := fourierInv_toLp_ae spectrum_integrable spectrum_memLp
    filter_upwards [hh, model_memLp.coeFn_toLp] with x hx hmodel
    exact hx.trans ((inverse_spectrum_eq_model x).trans hmodel.symm)
  rw [← he, FourierTransform.fourier_fourierInv_eq]
  exact spectrum_memLp.coeFn_toLp

private theorem integral_fourier_bound (f : ℝ → ℂ) (w : ℝ) :
    ‖𝓕 f w‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_real_eq]
  simpa only [Circle.norm_smul] using
    (norm_integral_le_integral_norm (fun x : ℝ => Real.fourierChar (-(x*w)) • f x))

theorem cutoff_fourier_bound : type_of% @OMA.S_mo_278928.main := by
  intro β hβ hs hzero
  obtain ⟨hr, hr₂⟩ := remainder_integrable hβ.continuous hs hzero
  have hb := cutoff_memLp hβ.continuous hs hzero
  let g : ℝ → ℂ := fun w => 𝓕 (remainder β) w + spectrum w
  have he : hr₂.toLp (remainder β) + model_memLp.toLp model =
      hb.toLp (cutoffReciprocal β) := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => sub_add_cancel _ _
  have hae : ((𝓕 (hb.toLp (cutoffReciprocal β)) : Lp ℂ 2 volume) : ℝ → ℂ)
      =ᵐ[volume] g := by
    rw [← he, FourierTransform.fourier_add]
    apply (Lp.coeFn_add _ _).trans
    exact (fourier_toLp_ae hr hr₂).add fourier_model_ae
  let B := (∫ x, ‖remainder β x‖) + Real.pi
  have hg (w : ℝ) : ‖g w‖ ≤ B :=
    (norm_add_le _ _).trans (add_le_add (integral_fourier_bound _ _) (spectrum_bound w))
  refine ⟨hb, g, B+B, hae, 1, zero_lt_one, fun T _ τ => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))

end MO278928

theorem OMA.solution : type_of% @OMA.S_mo_278928.main := MO278928.cutoff_fourier_bound

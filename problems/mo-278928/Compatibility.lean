import Mathlib.Analysis.Fourier.LpSpace

namespace MO278928

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace ContDiff

private theorem ae_eq_of_schwartz {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x • f x) = ∫ x, φ x • g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro φ hs hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hs' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa using h (hc'.toSchwartzMap hs')

private theorem integral_fourier_pair (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x • (𝓕 f) x) = ∫ x, (𝓕 g) x • f x := by
  have hf' : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    rfl
  simpa only [smul_eq_mul, mul_comm, Real.instFourierTransform, FourierTransform.fourier, hf']
    using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg

private theorem integral_inverse_pair (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x • (𝓕⁻ f) x) = ∫ x, (𝓕⁻ g) x • f x := by
  have hc : Continuous (fun z : ℝ × ℝ => (-innerₗ ℝ) z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ => -⟪z.1, z.2⟫_ℝ)
    exact (continuous_inner : Continuous (fun z : ℝ × ℝ => ⟪z.1, z.2⟫_ℝ)).neg
  have hf' : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    ext
    rfl
  simpa only [smul_eq_mul, mul_comm, Real.instFourierTransformInv, FourierTransformInv.fourierInv, hf']
    using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
      Real.continuous_fourierChar hc hf hg

private theorem continuous_integral_fourier {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem fourier_toLp_ae {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ((𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let L : Lp ℂ 2 volume := 𝓕 (hf₂.toLp f)
  apply ae_eq_of_schwartz ((Lp.memLp L).locallyIntegrable (by norm_num))
    (continuous_integral_fourier hf).locallyIntegrable
  intro φ
  have h := congrArg (fun D : 𝓢'(ℝ, ℂ) => D φ)
    (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  rw [integral_fourier_pair f φ hf φ.integrable]
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourier_coe]

theorem fourierInv_toLp_ae {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ((𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let L : Lp ℂ 2 volume := 𝓕⁻ (hf₂.toLp f)
  have hc : Continuous (𝓕⁻ f) := by
    rw [show 𝓕⁻ f = (𝓕 f) ∘ fun x => -x from funext (Real.fourierInv_eq_fourier_neg f)]
    exact (continuous_integral_fourier hf).comp continuous_neg
  apply ae_eq_of_schwartz ((Lp.memLp L).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro φ
  have h := congrArg (fun D : 𝓢'(ℝ, ℂ) => D φ)
    (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at h
  rw [integral_inverse_pair f φ hf φ.integrable]
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourierInv_coe]

end MO278928

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace MO492230

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable def gaussianCoordinate : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))

private noncomputable def gaussianDensity (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(z.1^2 + z.2^2)) / Real.pi)

private theorem measurable_gaussianDensity : Measurable gaussianDensity := by
  unfold gaussianDensity
  fun_prop

theorem gaussianCoordinate_density : gaussianCoordinate = volume.withDensity gaussianDensity := by
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hm : Measurable (gaussianPDF 0 (1/2)) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal
  rw [gaussianCoordinate, gaussianReal_of_var_ne_zero _ hv, prod_withDensity hm hm]
  congr 1
  funext z
  have hpdf (x : ℝ) : gaussianPDF 0 (1/2) x =
      ENNReal.ofReal (Real.exp (-x^2) / Real.sqrt Real.pi) := by
    rw [gaussianPDF_def]
    apply congrArg ENNReal.ofReal
    unfold gaussianPDFReal
    have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hc, sub_zero, show 2 * Real.pi * (1/2) = Real.pi by ring,
      show 2 * (1/2 : ℝ) = 1 by norm_num, div_one]
    ring
  rw [hpdf, hpdf, ← ENNReal.ofReal_mul (by positivity)]
  unfold gaussianDensity
  congr 1
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_add]
  ring_nf

noncomputable def radiusLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal (2*r*Real.exp (-(r^2))))

noncomputable def angleLaw : Measure ℝ :=
  (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity (fun _ =>
    ENNReal.ofReal (1 / (2 * Real.pi)))

instance : SigmaFinite radiusLaw := by unfold radiusLaw; infer_instance

instance : SigmaFinite angleLaw := by unfold angleLaw; infer_instance

private theorem measurable_polarCoord : Measurable (polarCoord : ℝ × ℝ → ℝ × ℝ) := by
  change Measurable (fun z : ℝ × ℝ =>
    (Real.sqrt (z.1^2 + z.2^2), Complex.arg (Complex.equivRealProd.symm z)))
  apply Measurable.prodMk (by fun_prop)
  exact Complex.measurable_arg.comp Complex.measurableEquivRealProd.symm.measurable

/-- A circular Gaussian splits into independent radius and angle in polar coordinates. -/
theorem gaussianCoordinate_map_polar :
    gaussianCoordinate.map polarCoord = radiusLaw.prod angleLaw := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun z : ℝ × ℝ => f (polarCoord z)) := hf.comp measurable_polarCoord
  rw [lintegral_map hf measurable_polarCoord, gaussianCoordinate_density,
    lintegral_withDensity_eq_lintegral_mul _ measurable_gaussianDensity hg]
  rw [← lintegral_comp_polarCoord_symm]
  unfold radiusLaw angleLaw
  rw [prod_withDensity (by fun_prop) measurable_const, Measure.prod_restrict,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have hr : 0 < p.1 := hp.1
  change ENNReal.ofReal p.1 *
    (gaussianDensity (polarCoord.symm p) * f (polarCoord (polarCoord.symm p))) = _
  rw [polarCoord.right_inv hp]
  have hsq : (polarCoord.symm p).1^2 + (polarCoord.symm p).2^2 = p.1^2 := by
    simp only [polarCoord_symm_apply]
    calc
      _ = p.1^2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [gaussianDensity, hsq]
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p.1 * Real.exp (-(p.1^2)))]
  congr 2
  field_simp

private theorem ae_exp_positive : ∀ᵐ x ∂expMeasure 1, x ∈ Ioi (0 : ℝ) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hc : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    norm_num
  have hz : expMeasure 1 (Iic 0) = 0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp (by
      simpa only [Measure.real, ENNReal.toReal_zero] using hc)
  rw [ae_iff]
  change expMeasure 1 (Ioi (0 : ℝ))ᶜ = 0
  rwa [compl_Ioi]

private theorem exp_one_density_positive :
    expMeasure 1 = (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal (Real.exp (-r))) := by
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem ae_exp_positive]
  rw [expMeasure, gammaMeasure, restrict_withDensity measurableSet_Ioi]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  rw [gammaPDF_of_nonneg (le_of_lt hr)]
  simp

/-- Squaring the Gaussian radius gives the unit exponential law. -/
theorem radiusLaw_map_square : radiusLaw.map (fun r : ℝ => r^2) = expMeasure 1 := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hsq : Measurable (fun r : ℝ => r^2) := by fun_prop
  have hg : Measurable (fun r : ℝ => f (r^2)) := hf.comp hsq
  rw [lintegral_map hf hsq, radiusLaw, exp_one_density_positive,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  have hi : (fun r : ℝ => r^2) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r^2
      exact pow_pos (show 0 < r from hr) _
    · intro hz
      exact ⟨Real.sqrt z, Real.sqrt_pos.mpr hz, Real.sq_sqrt (le_of_lt hz)⟩
  have hder (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*r) (Ioi 0) r := by
    have hd := (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi (0 : ℝ))
    norm_num at hd
    exact hd
  have hinj : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
    intro x hx y hy he
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp he
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
    (fun r => ENNReal.ofReal (Real.exp (-r)) * f r)
  rw [hi] at hchange
  simp only [Pi.mul_apply]
  rw [hchange]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hn : 0 < 2 * r := mul_pos two_pos hr
  dsimp only
  rw [abs_of_pos hn, ← mul_assoc, ← ENNReal.ofReal_mul hn.le]

noncomputable def unitAngle (θ : ℝ) : ℝ := (θ + Real.pi) / (2 * Real.pi)

private theorem measurable_unitAngle : Measurable unitAngle := by unfold unitAngle; fun_prop

theorem angleLaw_map_unitAngle :
    angleLaw.map unitAngle = volume.restrict (Ico 0 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hc : 0 < 2 * Real.pi := by positivity
  have hf' : Measurable (fun θ => f (unitAngle θ)) := hf.comp measurable_unitAngle
  rw [lintegral_map hf measurable_unitAngle, angleLaw,
    lintegral_withDensity_eq_lintegral_mul _ measurable_const hf']
  have himage : unitAngle '' Ioo (-Real.pi) Real.pi = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      change 0 < (θ + Real.pi) / (2 * Real.pi) ∧ (θ + Real.pi) / (2 * Real.pi) < 1
      exact ⟨div_pos (by linarith [hθ.1]) hc, (div_lt_iff₀ hc).mpr (by linarith [hθ.2])⟩
    · intro hx
      refine ⟨2 * Real.pi * x - Real.pi, ⟨?_, ?_⟩, ?_⟩
      · have h := mul_pos hc hx.1
        change -Real.pi < 2 * Real.pi * x - Real.pi
        linarith
      · have h := mul_lt_mul_of_pos_left hx.2 hc
        change 2 * Real.pi * x - Real.pi < Real.pi
        linarith
      · unfold unitAngle
        rw [sub_add_cancel, mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hder (x : ℝ) : HasDerivWithinAt unitAngle (1 / (2 * Real.pi)) (Ioo (-Real.pi) Real.pi) x :=
    (((hasDerivAt_id x).add_const Real.pi).div_const (2 * Real.pi)).hasDerivWithinAt
  have hinj : Function.Injective unitAngle := by
    intro x y he
    unfold unitAngle at he
    have hh := congrArg (fun z : ℝ => z * (2 * Real.pi)) he
    simp only [div_mul_cancel₀ _ hc.ne'] at hh
    exact add_right_cancel hh
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun x _ => hder x) hinj.injOn f
  rw [himage] at hchange
  rw [← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ico, hchange]
  simp only [Pi.mul_apply, abs_of_nonneg (one_div_nonneg.mpr hc.le)]

noncomputable def gaussianEnergyAngle (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (fun r : ℝ => r^2) unitAngle (polarCoord z)

/-- The squared radius and the angle in unit coordinates are independent. -/
theorem gaussianCoordinate_map_energyAngle :
    gaussianCoordinate.map gaussianEnergyAngle =
      (expMeasure 1).prod (volume.restrict (Ico 0 1)) := by
  have hs : Measurable (fun r : ℝ => r^2) := by fun_prop
  change gaussianCoordinate.map (Prod.map (fun r : ℝ => r^2) unitAngle ∘
    (polarCoord : ℝ × ℝ → ℝ × ℝ)) = _
  rw [← Measure.map_map (hs.prodMap measurable_unitAngle) measurable_polarCoord,
    gaussianCoordinate_map_polar, ← Measure.map_prod_map _ _ hs measurable_unitAngle,
    radiusLaw_map_square, angleLaw_map_unitAngle]

theorem gaussianCoordinate_ae_source :
    ∀ᵐ z ∂gaussianCoordinate, z ∈ polarCoord.source := by
  have h : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ polarCoord.source := by
    filter_upwards [polarCoord_source_ae_eq_univ] with z hz
    change polarCoord.source z
    rw [hz]
    exact mem_univ z
  rw [gaussianCoordinate_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Shifting angles to the unit interval adds π to the phase. The resulting
minus sign is common to all coordinates and cancels in Gram entries. -/
theorem gaussianEnergyAngle_reconstruct {z : ℝ × ℝ} (hz : z ∈ polarCoord.source) :
    Complex.equivRealProd.symm z =
      -(Real.sqrt (gaussianEnergyAngle z).1 : ℂ) *
        Complex.exp ((2 * Real.pi * (gaussianEnergyAngle z).2 : ℝ) * Complex.I) := by
  let p := polarCoord z
  have hp := polarCoord.map_source hz
  have hr : 0 < p.1 := hp.1
  have ht : 2 * Real.pi * unitAngle p.2 = p.2 + Real.pi := by
    unfold unitAngle
    field_simp
  have he : Complex.exp (((p.2 + Real.pi : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  change Complex.equivRealProd.symm z =
    -(Real.sqrt (p.1^2) : ℂ) * Complex.exp ((2 * Real.pi * unitAngle p.2 : ℝ) * Complex.I)
  rw [Real.sqrt_sq hr.le, ht, he, neg_mul_neg]
  have h := polarCoord.left_inv hz
  rw [← h]
  change Complex.measurableEquivRealProd.symm (polarCoord.symm p) = _
  rw [Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,
    Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

theorem measurable_gaussianEnergyAngle : Measurable gaussianEnergyAngle :=
  (Measurable.prodMap (by fun_prop : Measurable (fun r : ℝ => r^2)) measurable_unitAngle).comp
    measurable_polarCoord

/-- A row of independent Gaussian coordinates yields independent exponential
energies and independent uniform angles, with the two families independent. -/
theorem gaussianRow_map_energyAngle (d : ℕ) :
    (Measure.pi fun _ : Fin d => gaussianCoordinate).map
      (fun z : Fin d → ℝ × ℝ =>
        (fun i => (gaussianEnergyAngle (z i)).1, fun i => (gaussianEnergyAngle (z i)).2)) =
      (Measure.pi fun _ : Fin d => expMeasure 1).prod
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ico 0 1)) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have : IsProbabilityMeasure gaussianCoordinate := by unfold gaussianCoordinate; infer_instance
  let _ := Measure.isProbabilityMeasure_map (μ := gaussianCoordinate) measurable_gaussianEnergyAngle.aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  let f : (Fin d → ℝ × ℝ) → (Fin d → ℝ × ℝ) := fun z i => gaussianEnergyAngle (z i)
  have hf : Measurable f :=
    measurable_pi_lambda _ fun i => measurable_gaussianEnergyAngle.comp (measurable_pi_apply i)
  have hm : (Measure.pi fun _ : Fin d => gaussianCoordinate).map f =
      Measure.pi fun _ : Fin d => (expMeasure 1).prod (volume.restrict (Ico 0 1)) := by
    calc
      _ = Measure.pi (fun _ : Fin d => gaussianCoordinate.map gaussianEnergyAngle) :=
        Measure.pi_map_pi (μ := fun _ : Fin d => gaussianCoordinate)
          (f := fun _ => gaussianEnergyAngle) (fun _ => measurable_gaussianEnergyAngle.aemeasurable)
      _ = _ := by simp_rw [gaussianCoordinate_map_energyAngle]
  change (Measure.pi fun _ : Fin d => gaussianCoordinate).map ((e : _ → _) ∘ f) = _
  rw [← Measure.map_map e.measurable hf, hm]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => expMeasure 1) (fun _ => volume.restrict (Ico 0 1))).map_eq

end MO492230

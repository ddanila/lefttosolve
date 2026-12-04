import OMAStatements.S_mo_278928

namespace MO278928

open MeasureTheory Set OMA.S_mo_278928
open scoped ENNReal FourierTransform

private noncomputable def rate : ℂ := 2 * Real.pi
private noncomputable def weight : ℂ := -(Real.pi : ℂ) * Complex.I

noncomputable def spectrum : ℝ → ℂ :=
  fun w => weight * ((Ioi (0 : ℝ)).indicator (fun t => Complex.exp (-rate * t)) w -
    (Iic (0 : ℝ)).indicator (fun t => Complex.exp (rate * t)) w)

theorem spectrum_integrable : Integrable spectrum := by
  have hp : 0 < rate.re := by simp [rate, Real.pi_pos]
  have hl := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi (a := -rate) (by simpa) 0)
  have hr := (integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_complex_Iic hp 0)
  exact (hl.sub hr).const_mul weight

theorem spectrum_bound (w : ℝ) : ‖spectrum w‖ ≤ Real.pi := by
  have hw : ‖weight‖ = Real.pi := by
    simp [weight, abs_of_nonneg Real.pi_pos.le]
  by_cases h : 0 < w
  · have hn : w ∉ Iic (0 : ℝ) := not_le.mpr h
    have hm : w ∈ Ioi (0 : ℝ) := h
    simp only [spectrum, indicator_of_mem hm, indicator_of_notMem hn, sub_zero, norm_mul, hw,
      Complex.norm_exp]
    apply mul_le_of_le_one_right Real.pi_pos.le
    apply Real.exp_le_one_iff.mpr
    norm_num [rate, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_pos Real.pi_pos h]
  · have hn : w ∉ Ioi (0 : ℝ) := h
    have hh : w ∈ Iic (0 : ℝ) := le_of_not_gt h
    simp only [spectrum, indicator_of_notMem hn, indicator_of_mem hh, zero_sub, norm_mul, norm_neg, hw,
      Complex.norm_exp]
    apply mul_le_of_le_one_right Real.pi_pos.le
    apply Real.exp_le_one_iff.mpr
    norm_num [rate, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (show w ≤ 0 from hh)]

theorem spectrum_memLp : MemLp spectrum 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm spectrum_integrable.aestronglyMeasurable).mpr
  apply (spectrum_integrable.norm.const_mul Real.pi).mono'
    (spectrum_integrable.aestronglyMeasurable.norm.pow 2)
  exact Filter.Eventually.of_forall fun x => by
    change ‖‖spectrum x‖^2‖ ≤ Real.pi * ‖spectrum x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (spectrum_bound x) (norm_nonneg _)

theorem inverse_spectrum_eq_model (x : ℝ) : 𝓕⁻ spectrum x = model x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  let a := -rate + rate * (x : ℂ) * Complex.I
  let b := rate + rate * (x : ℂ) * Complex.I
  have ha : a.re < 0 := by simp [a, rate, Real.pi_pos]
  have hb : 0 < b.re := by simp [b, rate, Real.pi_pos]
  have hpoint (w : ℝ) :
      Complex.exp (↑(-2 * Real.pi * w * -x) * Complex.I) • spectrum w =
        weight * ((Ioi (0 : ℝ)).indicator (fun t => Complex.exp (a*t)) w -
          (Iic (0 : ℝ)).indicator (fun t => Complex.exp (b*t)) w) := by
    have hp : Complex.exp (↑(-2 * Real.pi * w * -x) * Complex.I) *
        Complex.exp (-rate * w) = Complex.exp (a*w) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      dsimp [a, rate]
      ring
    have hq : Complex.exp (↑(-2 * Real.pi * w * -x) * Complex.I) *
        Complex.exp (rate * w) = Complex.exp (b*w) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      dsimp [b, rate]
      ring
    by_cases hw : w ∈ Ioi (0 : ℝ)
    · have hnot : w ∉ Iic (0 : ℝ) := not_le.mpr (show 0 < w from hw)
      simp only [spectrum, indicator_of_mem hw, indicator_of_notMem hnot,
        sub_zero, smul_eq_mul, ← hp]
      ring
    · have hn : w ∈ Iic (0 : ℝ) := le_of_not_gt (show ¬0 < w from hw)
      simp only [spectrum, indicator_of_notMem hw, indicator_of_mem hn,
        zero_sub, smul_eq_mul, ← hq]
      ring
  have hl := (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi ha 0)
  have hr := (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic hb 0)
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub hl hr,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
    integral_exp_mul_complex_Ioi ha, integral_exp_mul_complex_Iic hb]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hc : (1 + (x : ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (1 + x^2 : ℝ) ≠ 0 by positivity)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  unfold model weight
  push_cast
  field_simp [ha', hb', hc]
  dsimp [a, b, rate]
  ring_nf
  rw [Complex.I_sq]
  ring

end MO278928

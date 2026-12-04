import Mathlib
import OMAStatements.S_mo_314793
import MO314793.Mixture
import MO314793.Race
import MO314793.Series
import MO314793.Semicircle

namespace MO314793

open Real Set MeasureTheory intervalIntegral OMA.S_mo_314793

private theorem affine_radicals {r v : ℝ} (hr : 0 < r) (hr1 : r < 1) (hv : 0 < v) :
    let a := 1 - r
    let b := 1 + r
    let h := b - a
    (∫ x in a..b, sqrt (r ^ 2 - (x - 1) ^ 2) / x * sqrt ((1 + x / v) ^ 2 - r ^ 2)) =
      h ^ 2 * sqrt (a * (1 + v) * (a + v * b)) / (v * a) * (π / 8) *
        lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b)) := by
  dsimp only
  set a := 1 - r with ha
  set b := 1 + r with hb
  set h := b - a with hh
  let A := a * (1 + v)
  let B := a + v * b
  have ha0 : 0 < a := sub_pos.mpr hr1
  have hb0 : 0 < b := by linarith
  have hh0 : 0 < h := by linarith
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  let f (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2) / x * sqrt ((1 + x / v) ^ 2 - r ^ 2)
  let g (t : ℝ) := sqrt (t * (1 - t)) * sqrt (1 - (-h / A) * t) *
    sqrt (1 - (-h / B) * t) / (1 - (-h / a) * t)
  let K := h * sqrt (A * B) / (v * a)
  have he (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : f (h * t + a) = K * g t := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have ht' : 0 ≤ t * (1 - t) := by positivity
    have hx : 0 < h * t + a := by positivity
    have h1 : 0 ≤ 1 - (-h / A) * t := by
      rw [neg_div, neg_mul, sub_neg_eq_add]
      positivity
    have h2 : 0 ≤ 1 - (-h / B) * t := by
      rw [neg_div, neg_mul, sub_neg_eq_add]
      positivity
    have hden : 1 - (-h / a) * t = (h * t + a) / a := by
      field_simp [ha0.ne']
      ring
    have hs1 : r ^ 2 - (h * t + a - 1) ^ 2 = h ^ 2 * (t * (1 - t)) := by
      rw [hh, ha, hb]
      ring
    have hmul :
        (1 + (h * t + a) / v) ^ 2 - r ^ 2 =
          ((A * B) * ((1 - (-h / A) * t) * (1 - (-h / B) * t))) / v ^ 2 := by
      field_simp [hv.ne', hA0.ne', hB0.ne']
      dsimp [A, B]
      rw [ha, hb]
      ring
    unfold f g K
    rw [hs1, sqrt_mul (sq_nonneg h), sqrt_sq hh0.le, hmul, sqrt_div (by positivity),
      sqrt_mul (by positivity : 0 ≤ A * B), sqrt_mul h1, sqrt_sq hv.le]
    rw [hden]
    field_simp [hx.ne', ha0.ne', hv.ne']
  change (∫ x in a..b, f x) = _
  have hchange := smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f h a
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hchange
  rw [← hchange, smul_eq_mul, integral_congr he, intervalIntegral.integral_const_mul]
  change h * (K * (∫ t in (0 : ℝ)..1, g t)) =
    h ^ 2 * sqrt (A * B) / (v * a) * (π / 8) * lauricella (-h / a) (-h / A) (-h / B)
  unfold lauricella K
  change h * (h * sqrt (A * B) / (v * a) * (∫ t in (0 : ℝ)..1, g t)) =
    _ * ((8 / π) * (∫ t in (0 : ℝ)..1, g t))
  field_simp [ha0.ne', hv.ne', pi_ne_zero]

theorem winProbability_eq_closedForm {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hv : 0 < v) :
    winProbability p v = closedForm p v := by
  rcases hp1.eq_or_lt with rfl | hp1
  · exact winProbability_one v
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hr : 0 < rateRadius p := by unfold rateRadius; positivity
  have hr1 := semicircle_rateRadius_lt_one hp hp1.le
  set r := rateRadius p
  have hrsq : r ^ 2 = 4 * p * (1 - p) := by
    change (2 * sqrt (p * (1 - p))) ^ 2 = _
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  set a := 1 - r
  set b := 1 + r
  set h := b - a
  let g (x : ℝ) := sqrt ((1 + x / v) ^ 2 - r ^ 2)
  let f (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2) / x * g x
  have ha : 0 < a := sub_pos.mpr hr1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  rw [winProbability_eq_sqrtIntegral hp hp1 hv, ← hrsq]
  have hmeasure : (∫ x, g x ∂rateMeasure p) =
      (2 * π * (1 - p))⁻¹ * ∫ x in a..b, f x := by
    rw [rateMeasure, integral_densityOn (by unfold rateDensity; fun_prop)]
    · change (∫ x in Icc a b, rateDensity p x * g x) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [rateDensity, f, div_eq_mul_inv]
      ring
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
      have := rateInterval_pos hp hp1.le hx
      unfold rateDensity
      positivity
  change (1 + p / v) / (2 * (1 - p)) - (∫ x, g x ∂rateMeasure p) / (2 * (1 - p)) = _
  rw [hmeasure]
  have hEuler := affine_radicals hr hr1 hv
  change (∫ x in a..b, f x) =
    h ^ 2 * sqrt (a * (1 + v) * (a + v * b)) / (v * a) * (π / 8) *
      lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b)) at hEuler
  rw [hEuler, closedForm, if_neg hp1.ne]
  change _ - _ = _ - h ^ 2 * sqrt (a * (1 + v) * (a + v * b)) /
    (32 * (1 - p) ^ 2 * v * a) * lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b))
  field_simp [pi_ne_zero, hq.ne', hv.ne', ha.ne']; ring

end MO314793

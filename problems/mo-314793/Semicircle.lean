import Mathlib

namespace MO314793

open Real Set intervalIntegral

private theorem cosDenom_pos {y r : ℝ} (hy : |r| < y) (t : ℝ) :
    0 < y + r * cos t := by
  have h : |r * cos t| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos t, cos_le_one t⟩)
  linarith [(neg_abs_le (r * cos t))]

private theorem integral_sinSq_div_cos {y r : ℝ} (hy : |r| < y) :
    (∫ t in 0..π, r ^ 2 * sin t ^ 2 / (y + r * cos t)) =
      π * (y - sqrt (y ^ 2 - r ^ 2)) := by
  have hd0 : 0 < y ^ 2 - r ^ 2 := by
    nlinarith [sq_abs r, mul_pos (sub_pos.mpr hy)
      (show 0 < y + |r| by linarith [abs_nonneg r])]
  let d := sqrt (y ^ 2 - r ^ 2)
  have hd : d ^ 2 = y ^ 2 - r ^ 2 := sq_sqrt hd0.le
  have hdpos : 0 < d := sqrt_pos.2 hd0
  let B := y + d
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg r]
  let D (t : ℝ) := B + r * cos t
  have hD (t : ℝ) : 0 < D t := by
    dsimp [D, B]
    linarith [cosDenom_pos hy t]
  let F (t : ℝ) := y * t - r * sin t - d * (t - 2 * arctan (r * sin t / D t))
  have hderiv (t : ℝ) : HasDerivAt F (r ^ 2 * sin t ^ 2 / (y + r * cos t)) t := by
    have hsin := (hasDerivAt_sin t).const_mul r
    have hcos := ((hasDerivAt_cos t).const_mul r).const_add B
    have hquot := hsin.div hcos (hD t).ne'
    have hangle := (hasDerivAt_arctan (r * sin t / D t)).comp t hquot
    have htrig := sin_sq_add_cos_sq t
    have hnum : r * cos t * D t - r * sin t * (r * -sin t) =
        r * (B * cos t + r) := by
      unfold D
      linear_combination r ^ 2 * htrig
    have hden : D t ^ 2 + (r * sin t) ^ 2 = 2 * B * (y + r * cos t) := by
      unfold D B
      linear_combination hd + r ^ 2 * htrig
    have hdenpos : 0 < D t ^ 2 + (r * sin t) ^ 2 :=
      add_pos_of_pos_of_nonneg (pow_pos (hD t) _) (sq_nonneg _)
    have hangle' : HasDerivAt (fun t => arctan (r * sin t / D t))
        (r * (B * cos t + r) / (2 * B * (y + r * cos t))) t := by
      have he :
          (1 / (1 + (r * sin t / D t) ^ 2)) *
              ((r * cos t * D t - r * sin t * (r * -sin t)) / D t ^ 2) =
            r * (B * cos t + r) / (2 * B * (y + r * cos t)) := by
        rw [hnum, ← hden]
        field_simp [(hD t).ne', hdenpos.ne']
      rw [← he]
      exact hangle
    have hF := ((hasDerivAt_id t).const_mul y).sub hsin |>.sub
      (((hasDerivAt_id t).sub (hangle'.const_mul 2)).const_mul d)
    have he : r ^ 2 * sin t ^ 2 / (y + r * cos t) = y * 1 - r * cos t -
        d * (1 - 2 * (r * (B * cos t + r) / (2 * B * (y + r * cos t)))) := by
      field_simp [(cosDenom_pos hy t).ne', hB.ne']
      unfold B
      linear_combination (y + d) * r ^ 2 * htrig + y * hd
    rw [he]
    exact hF
  have hcont : Continuous fun t : ℝ => r ^ 2 * sin t ^ 2 / (y + r * cos t) := by
    fun_prop (disch := exact fun t => (cosDenom_pos hy t).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
  simp [F, D]
  ring

private theorem sqrt_semicircle_cos {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ uIcc 0 π) :
    sqrt (r ^ 2 - (-r * cos t) ^ 2) = r * sin t := by
  have ht' : t ∈ Icc 0 π := by simpa [uIcc_of_le pi_pos.le] using ht
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2
  rw [show r ^ 2 - (-r * cos t) ^ 2 = (r * sin t) ^ 2 by
    linear_combination -(r ^ 2) * sin_sq_add_cos_sq t,
    sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hr hs)]

theorem semicircle_stieltjes {y r : ℝ} (hr : 0 ≤ r) (hy : r < y) :
    (∫ x in -r..r, sqrt (r ^ 2 - x ^ 2) / (y + x)) =
      π * (y - sqrt (y ^ 2 - r ^ 2)) := by
  let g (x : ℝ) := sqrt (r ^ 2 - x ^ 2) / (y + x)
  let f (t : ℝ) := -r * cos t
  have hf (t : ℝ) : HasDerivAt f (r * sin t) t := by
    simpa [f] using (hasDerivAt_cos t).const_mul (-r)
  have hg : ContinuousOn g (f '' uIcc 0 π) := by
    apply (continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
    rintro x ⟨t, _, rfl⟩
    exact (cosDenom_pos (y := y) (r := -r) (by rwa [abs_neg, abs_of_nonneg hr]) t).ne'
  have hchange := integral_comp_mul_deriv' (fun t _ => hf t)
    ((continuous_sin.const_mul r).continuousOn) hg
  have harg (t : ℝ) (ht : t ∈ uIcc 0 π) :
      (g ∘ f) t * (r * sin t) = (-r) ^ 2 * sin t ^ 2 / (y + (-r) * cos t) := by
    simp only [Function.comp_apply, g, f, sqrt_semicircle_cos hr ht]
    ring
  change (∫ x in -r..r, g x) = _
  calc
    _ = ∫ t in 0..π, (g ∘ f) t * (r * sin t) := by
      simpa [f] using hchange.symm
    _ = ∫ t in 0..π, (-r) ^ 2 * sin t ^ 2 / (y + (-r) * cos t) :=
      integral_congr harg
    _ = _ := by
      simpa only [neg_sq] using
        integral_sinSq_div_cos (y := y) (r := -r) (by rwa [abs_neg, abs_of_nonneg hr])

theorem shifted_semicircle_stieltjes {r s : ℝ} (hr : 0 ≤ r) (hy : r < 1 + s) :
    (∫ x in 1 - r..1 + r, sqrt (r ^ 2 - (x - 1) ^ 2) / (x + s)) =
      π * (1 + s - sqrt ((1 + s) ^ 2 - r ^ 2)) := by
  let g (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2) / (x + s)
  have h := integral_comp_add_right (a := -r) (b := r) (f := g) 1
  change (∫ x in 1 - r..1 + r, g x) = _
  rw [show 1 - r = -r + 1 by ring, add_comm 1 r, ← h]
  calc
    _ = ∫ x in -r..r, sqrt (r ^ 2 - x ^ 2) / (1 + s + x) := by
      apply integral_congr
      intro x _
      simp only [g, add_sub_cancel_right]
      rw [show x + 1 + s = 1 + s + x by ring]
    _ = _ := semicircle_stieltjes hr hy

theorem semicircle_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in -r..r, sqrt (r ^ 2 - x ^ 2)) = π * r ^ 2 / 2 := by
  let g (x : ℝ) := sqrt (r ^ 2 - x ^ 2)
  let f (t : ℝ) := -r * cos t
  have hf (t : ℝ) : HasDerivAt f (r * sin t) t := by
    simpa [f] using (hasDerivAt_cos t).const_mul (-r)
  have hg : Continuous g := continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hchange := integral_comp_mul_deriv (a := 0) (b := π) (fun t _ => hf t)
    ((continuous_sin.const_mul r).continuousOn) hg
  calc
    _ = ∫ t in 0..π, (g ∘ f) t * (r * sin t) := by
      simpa [f, g] using hchange.symm
    _ = ∫ t in 0..π, r ^ 2 * sin t ^ 2 := by
      apply integral_congr
      intro t ht
      simp only [Function.comp_apply, g, f, sqrt_semicircle_cos hr ht]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sin_sq]
      simp
      ring

theorem shifted_semicircle_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in 1 - r..1 + r, sqrt (r ^ 2 - (x - 1) ^ 2)) = π * r ^ 2 / 2 := by
  let g (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2)
  have h := integral_comp_add_right (a := -r) (b := r) (f := g) 1
  change (∫ x in 1 - r..1 + r, g x) = _
  rw [show 1 - r = -r + 1 by ring, add_comm 1 r, ← h]
  simpa only [g, add_sub_cancel_right] using semicircle_integral hr

theorem semicircle_rateRadius_lt_one {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    2 * sqrt (p * (1 - p)) < 1 := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hs := sq_sqrt (mul_nonneg (by linarith : 0 ≤ p) hq)
  have hn := sqrt_nonneg (p * (1 - p))
  by_contra! h
  nlinarith [sq_pos_of_pos (show 0 < 2 * p - 1 by linarith),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * sqrt (p * (1 - p)) + 1 by positivity)]

theorem rateDensity_stieltjes {p s : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hs : 0 ≤ s) :
    let r := 2 * sqrt (p * (1 - p))
    (∫ x in 1 - r..1 + r, (sqrt (r ^ 2 - (x - 1) ^ 2) / (2 * π * (1 - p))) / (x + s)) =
      (1 + s - sqrt ((1 + s) ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  dsimp only
  set r := 2 * sqrt (p * (1 - p))
  have hr : 0 ≤ r := by positivity
  have hr1 : r < 1 := semicircle_rateRadius_lt_one hp hp1.le
  have hq : 0 < 1 - p := by linarith
  have hrsq : r ^ 2 = 4 * p * (1 - p) := by
    change (2 * sqrt (p * (1 - p))) ^ 2 = _
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  calc
    _ = ∫ x in 1 - r..1 + r,
        (2 * π * (1 - p))⁻¹ * (sqrt (r ^ 2 - (x - 1) ^ 2) / (x + s)) := by
      apply integral_congr
      intro x _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_const_mul, shifted_semicircle_stieltjes hr (by linarith), hrsq]
      field_simp [Real.pi_ne_zero, hq.ne']

theorem rateDensity_mixing_mass {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    let r := 2 * sqrt (p * (1 - p))
    (∫ x in 1 - r..1 + r, (sqrt (r ^ 2 - (x - 1) ^ 2) / (2 * π * (1 - p))) / x) = 1 := by
  have hs : sqrt (1 - 4 * p * (1 - p)) = 2 * p - 1 := by
    rw [show 1 - 4 * p * (1 - p) = (2 * p - 1) ^ 2 by ring,
      sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  have he := rateDensity_stieltjes hp hp1 (s := 0) le_rfl
  simp only [add_zero, one_pow, hs] at he
  dsimp only
  rw [he, show 1 - (2 * p - 1) = 2 * (1 - p) by ring,
    div_self (by linarith : 2 * (1 - p) ≠ 0)]

end MO314793

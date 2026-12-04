import HeartParametrization

namespace MO464148

noncomputable def tangentX (R t : ℝ) : ℝ :=
  3 * Real.sqrt R * R * Real.sin t * Real.cos t

noncomputable def tangentY (R t : ℝ) : ℝ :=
  let s := horizontal R t ^ 2
  let q := Real.sqrt (radicand R s)
  R * Real.cos t - Real.sqrt R * q / 2 +
    Real.sqrt R * R * (Real.cos t)^2 * (8*s + 4*R - 1) / (2*q)

theorem hasDerivAt_heart {R : ℝ} (hR : 1 < R) (t : ℝ) :
    HasDerivAt (fun t => (horizontal R t ^ 3, ordinate R t))
      (Real.sin t * tangentX R t, Real.sin t * tangentY R t) t := by
  let r := Real.sqrt R
  let u := horizontal R
  let S := fun t => u t ^ 2
  let Q := fun t => radicand R (S t)
  let q := fun t => Real.sqrt (Q t)
  have hr : r ^ 2 = R := Real.sq_sqrt (by linarith)
  have hU : HasDerivAt u (r * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul r
  have hS : HasDerivAt S (2 * R * Real.sin t * Real.cos t) t := by
    have hc : (2 : ℝ) * u t ^ (2 - 1) * (r * Real.cos t) =
        2 * R * Real.sin t * Real.cos t := by
      change 2 * (r * Real.sin t) ^ (2 - 1) * (r * Real.cos t) = _
      norm_num
      linear_combination (2 * Real.sin t * Real.cos t) * hr
    convert! hU.pow 2 using 1
    exact hc.symm
  have hQ : HasDerivAt Q ((8 * S t + 4 * R - 1) * (2 * R * Real.sin t * Real.cos t)) t := by
    have hp := (((hS.pow 2).const_mul 4).add (hS.const_mul (4*R-1))).add_const (4*R^2-R)
    have hfun : Q = fun x => 4 * (S x)^2 + (4*R-1)*S x + (4*R^2-R) := by
      funext x
      unfold Q radicand
      ring
    rw [hfun]
    convert! hp using 1
    norm_num
    ring
  have hq : HasDerivAt q ((1 / (2 * q t)) *
      ((8 * S t + 4 * R - 1) * (2 * R * Real.sin t * Real.cos t))) t :=
    (Real.hasDerivAt_sqrt (radicand_pos hR (sq_nonneg (u t))).ne').comp t hQ
  have hX : HasDerivAt (fun t => u t ^ 3) (Real.sin t * tangentX R t) t := by
    have hc : (3 : ℝ) * u t ^ (3 - 1) * (r * Real.cos t) =
        Real.sin t * tangentX R t := by
      change 3 * (r * Real.sin t) ^ (3 - 1) * (r * Real.cos t) =
        Real.sin t * (3 * r * R * Real.sin t * Real.cos t)
      norm_num
      linear_combination (3*r*Real.sin t^2*Real.cos t) * hr
    convert! hU.pow 3 using 1
    exact hc.symm
  have hY : HasDerivAt (ordinate R) (Real.sin t * tangentY R t) t := by
    have hh := (hS.add (((Real.hasDerivAt_cos t).const_mul r).mul hq)).div_const 2
    have hcoef :
        (2 * R * Real.sin t * Real.cos t + (r * -Real.sin t * q t +
          r * Real.cos t * (1 / (2 * q t) *
            ((8 * S t + 4 * R - 1) * (2 * R * Real.sin t * Real.cos t))))) / 2 =
        Real.sin t * tangentY R t := by
      change _ = Real.sin t * (R * Real.cos t - r * q t / 2 +
          r * R * (Real.cos t)^2 * (8 * S t + 4*R-1) / (2*q t))
      ring
    rw [← hcoef]
    exact hh
  exact hX.prodMk hY

theorem tangent_ne_zero {R : ℝ} (hR : 1 < R) (t : ℝ) :
    (tangentX R t, tangentY R t) ≠ (0, 0) := by
  intro h
  have hx : tangentX R t = 0 := congrArg Prod.fst h
  have hy : tangentY R t = 0 := congrArg Prod.snd h
  have hR₀ : 0 < R := by linarith
  have hr := Real.sqrt_pos.mpr hR₀
  have hq := Real.sqrt_pos.mpr (radicand_pos hR (sq_nonneg (horizontal R t)))
  by_cases hs : Real.sin t = 0
  · have hc : Real.cos t ^ 2 = 1 := by
      simpa [hs] using Real.sin_sq_add_cos_sq t
    have hcn : Real.cos t ≠ 0 := by
      intro hz
      simp [hz] at hc
    let q := Real.sqrt (radicand R 0)
    have hq₀ : 0 < q := Real.sqrt_pos.mpr (radicand_pos hR (by norm_num))
    have hqs : q ^ 2 = R * (4*R-1) := by
      unfold q
      rw [Real.sq_sqrt (radicand_pos hR (by norm_num)).le]
      unfold radicand
      ring
    have hy' : tangentY R t = R * Real.cos t := by
      unfold tangentY horizontal
      simp only [hs, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), hc, zero_add, mul_one]
      change R * Real.cos t - Real.sqrt R * q / 2 +
        Real.sqrt R * R * (4*R - 1) / (2*q) = R * Real.cos t
      field_simp [hq₀.ne']
      linear_combination -(Real.sqrt R) * hqs
    rw [hy'] at hy
    exact mul_ne_zero hR₀.ne' hcn hy
  · by_cases hc : Real.cos t = 0
    · unfold tangentY at hy
      simp [hc] at hy
      exact hq.ne' (hy.resolve_left hr.ne')
    · unfold tangentX at hx
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne')
        hR₀.ne') hs) hc hx

open scoped ContDiff in
theorem contDiff_tangent {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ ∞ (fun t => (tangentX R t, tangentY R t)) := by
  let s := fun t => horizontal R t ^ 2
  let q := fun t => Real.sqrt (radicand R (s t))
  have hs : ContDiff ℝ ∞ s := by unfold s horizontal; fun_prop
  have hq₀ : ContDiff ℝ ∞ (fun t => radicand R (s t)) := by unfold radicand; fun_prop
  have hq : ContDiff ℝ ∞ q :=
    hq₀.sqrt (fun t => (radicand_pos hR (sq_nonneg (horizontal R t))).ne')
  have hx : ContDiff ℝ ∞ (tangentX R) := by unfold tangentX; fun_prop
  have hnum : ContDiff ℝ ∞
      (fun t => Real.sqrt R * R * (Real.cos t)^2 * (8*s t + 4*R-1)) := by fun_prop
  have hden : ContDiff ℝ ∞ (fun t => 2 * q t) := by fun_prop
  have hfrac := hnum.div hden (fun t => mul_ne_zero (by norm_num)
    (Real.sqrt_pos.mpr (radicand_pos hR (sq_nonneg (horizontal R t)))).ne')
  have hmain : ContDiff ℝ ∞ (fun t => R * Real.cos t - Real.sqrt R * q t / 2) := by
    fun_prop
  exact hx.prodMk (hmain.add hfrac)

end MO464148

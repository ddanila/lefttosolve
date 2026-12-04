import HeartTangent

namespace MO464148

open Filter Set
open scoped Topology

private theorem analytic_sqrt_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr2 : r^2 = x := Real.sq_sqrt hx.le
  have hs : AnalyticAt ℝ (fun y : ℝ => y^2) r := analyticAt_id.pow 2
  have hd : deriv (fun y : ℝ => y^2) r ≠ 0 := by
    rw [(hasDerivAt_pow 2 r).deriv]
    positivity
  rw [← hr2]
  apply (analyticAt_comp_iff_of_deriv_ne_zero hs hd).mp
  apply analyticAt_id.congr
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (Real.sqrt_sq (le_of_lt (show 0 < y from hy))).symm

noncomputable def tangentLength (R t : ℝ) : ℝ :=
  Real.sqrt (tangentX R t ^ 2 + tangentY R t ^ 2)

noncomputable def signedTangentX (R t : ℝ) : ℝ := tangentX R t / tangentLength R t
noncomputable def signedTangentY (R t : ℝ) : ℝ := tangentY R t / tangentLength R t

theorem tangentLength_pos {R : ℝ} (hR : 1 < R) (t : ℝ) :
    0 < tangentLength R t := by
  apply Real.sqrt_pos.mpr
  by_contra! h
  have hx : tangentX R t = 0 := by nlinarith [sq_nonneg (tangentY R t)]
  have hy : tangentY R t = 0 := by nlinarith [sq_nonneg (tangentX R t)]
  exact tangent_ne_zero hR t (Prod.ext hx hy)

theorem signedTangent_unit {R : ℝ} (hR : 1 < R) (t : ℝ) :
    signedTangentX R t ^ 2 + signedTangentY R t ^ 2 = 1 := by
  have hn := (tangentLength_pos hR t).ne'
  unfold signedTangentX signedTangentY
  rw [div_pow, div_pow, ← add_div]
  apply (div_eq_iff (pow_ne_zero _ hn)).mpr
  rw [one_mul]
  unfold tangentLength
  exact (Real.sq_sqrt (by positivity)).symm

theorem analytic_signedTangent {R : ℝ} (hR : 1 < R) (t : ℝ) :
    AnalyticAt ℝ (signedTangentX R) t ∧ AnalyticAt ℝ (signedTangentY R) t := by
  let s := fun t => horizontal R t ^ 2
  let q := fun t => Real.sqrt (radicand R (s t))
  have hs₀ : AnalyticAt ℝ (horizontal R) t := by
    unfold horizontal
    exact analyticAt_const.mul Real.analyticAt_sin
  have hs : AnalyticAt ℝ s t := hs₀.pow 2
  have hrad : AnalyticAt ℝ (fun t => radicand R (s t)) t := by
    unfold radicand
    exact (((analyticAt_const.mul (hs.pow 2)).add (analyticAt_const.mul hs)).add
      analyticAt_const).sub analyticAt_const
  have hqpos : 0 < q t := Real.sqrt_pos.mpr (radicand_pos hR (sq_nonneg (horizontal R t)))
  have hq : AnalyticAt ℝ q t :=
    (analytic_sqrt_pos (radicand_pos hR (sq_nonneg (horizontal R t)))).comp (f := fun z => radicand R (s z)) hrad
  have hx : AnalyticAt ℝ (tangentX R) t := by
    unfold tangentX
    exact (analyticAt_const.mul Real.analyticAt_sin).mul Real.analyticAt_cos
  have hnum : AnalyticAt ℝ
      (fun t => Real.sqrt R * R * (Real.cos t)^2 * (8*s t + 4*R-1)) t :=
    (analyticAt_const.mul (Real.analyticAt_cos.pow 2)).mul
      (((analyticAt_const.mul hs).add analyticAt_const).sub analyticAt_const)
  have hden : AnalyticAt ℝ (fun t => 2 * q t) t := analyticAt_const.mul hq
  have hfrac := hnum.div hden (mul_ne_zero (by norm_num) hqpos.ne')
  have hy : AnalyticAt ℝ (tangentY R) t :=
    ((analyticAt_const.mul Real.analyticAt_cos).sub
      ((analyticAt_const.mul hq).div analyticAt_const (by norm_num))).add hfrac
  have hsum : AnalyticAt ℝ (fun t => tangentX R t^2 + tangentY R t^2) t :=
    (hx.pow 2).add (hy.pow 2)
  have hpos : 0 < tangentX R t^2 + tangentY R t^2 :=
    Real.sqrt_pos.mp (tangentLength_pos hR t)
  have hlen : AnalyticAt ℝ (tangentLength R) t := (analytic_sqrt_pos hpos).comp (f := fun z => tangentX R z^2 + tangentY R z^2) hsum
  exact ⟨hx.div hlen (tangentLength_pos hR t).ne', hy.div hlen (tangentLength_pos hR t).ne'⟩

private theorem finite_deriv_zeros {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    {x y : ℝ} (hne : f x ≠ f y) (a b : ℝ) :
    {t ∈ Icc a b | deriv f t = 0}.Finite := by
  by_contra hinf
  let S := {t ∈ Icc a b | deriv f t = 0}
  have hS : S.Infinite := hinf
  obtain ⟨z, _, hz⟩ := hS.exists_accPt_of_subset_isCompact isCompact_Icc
    (fun _ ht => ht.1)
  have hfreq : ∃ᶠ t in 𝓝[≠] z, deriv f t = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hz).mono (fun _ ht => ht.2)
  have ha : AnalyticOnNhd ℝ (deriv f) univ := fun t _ => (hf t).deriv
  have hall := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) hfreq
  exact hne (is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => hall (mem_univ t)) x y)

theorem finite_tangentX_deriv_zero {R : ℝ} (hR : 1 < R) (a b : ℝ) :
    {t ∈ Icc a b | deriv (signedTangentX R) t = 0}.Finite := by
  apply finite_deriv_zeros (fun t => (analytic_signedTangent hR t).1)
    (x := 0) (y := Real.pi / 4)
  have hz : signedTangentX R 0 = 0 := by
    simp [signedTangentX, tangentX]
  have hp : 0 < signedTangentX R (Real.pi / 4) := by
    unfold signedTangentX
    apply div_pos _ (tangentLength_pos hR _)
    unfold tangentX
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hR₀ : 0 < R := by linarith
    positivity
  rw [hz]
  exact hp.ne

end MO464148

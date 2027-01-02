import Tight

/-!
The Euclidean plane uses the operator norm of the iterated Fréchet derivative.
A separable test has a symmetric Hessian. Keep some of its smaller
singular value squared, instead of using the full sum of squares.
-/
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2
abbrev E := WithLp 2 (ℝ × ℝ)

abbrev X := WithLp.fstL 2 ℝ ℝ ℝ
abbrev Y := WithLp.sndL 2 ℝ ℝ ℝ
def xy (x y : ℝ) : E := WithLp.toLp 2 (x,y)

def prod (g h : ℝ → ℝ) (z : E) := g (X z) * h (Y z)
def bump (g : ℝ → ℝ) := prod g g

variable {g h : ℝ → ℝ} {a b c : ℝ}

theorem sq_coords (v : E) : ‖v‖ ^ 2 = (X v)^2 + (Y v)^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,sq_abs]
  rfl

theorem smooth (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (prod g h) :=
  (hg.comp X.contDiff).mul (hh.comp Y.contDiff)

theorem compact (hg : HasCompactSupport g) (hh : HasCompactSupport h) :
    HasCompactSupport (prod g h) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hc : IsCompact (e.symm '' (tsupport g ×ˢ tsupport h)) :=
    (IsCompact.prod hg hh).image e.symm.continuous
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro z hz
  have ht := ne_zero_and_ne_zero_of_mul (show g (X z) * h (Y z) ≠ 0 from hz)
  exact ⟨e z,⟨subset_tsupport _ ht.1,subset_tsupport _ ht.2⟩,e.symm_apply_apply _⟩

theorem dprod (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (z : E) :
    HasFDerivAt (prod g h)
      (prod g (deriv h) z • Y + prod (deriv g) h z • X) z := by
  have hx := (hg (X z)).hasDerivAt.comp_hasFDerivAt z X.hasFDerivAt
  have hy := (hh (Y z)).hasDerivAt.comp_hasFDerivAt z Y.hasFDerivAt
  have H := hx.mul hy
  simp only [Function.comp_apply,smul_smul] at H
  rw [mul_comm (h (Y z))] at H
  exact H

theorem hessian (hg : ContDiff ℝ ∞ g) (z v w : E) :
    fderiv ℝ (fderiv ℝ (bump g)) z v w =
      (prod (deriv (deriv g)) g z * X v + bump (deriv g) z * Y v) * X w +
      (bump (deriv g) z * X v + prod g (deriv (deriv g)) z * Y v) * Y w := by
  obtain ⟨h0,h1⟩ := contDiff_infty_iff_deriv.mp hg
  have h2 := (contDiff_infty_iff_deriv.mp h1).1
  have he : fderiv ℝ (bump g) =
      (fun x => prod g (deriv g) x • Y) + (fun x => prod (deriv g) g x • X) :=
    funext fun x => (dprod h0 h0 x).fderiv
  have H := ((dprod h0 h2 z).smul_const Y).add ((dprod h2 h0 z).smul_const X)
  rw [he,H.fderiv]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_eq_mul,bump]
  ring

theorem linear_sq (L : E →L[ℝ] ℝ) (he : ∀ v, L v = a * X v + b * Y v) :
    ‖L‖^2 = a^2 + b^2 := by
  have ha : 0 ≤ a^2+b^2 := by positivity
  apply le_antisymm
  · have H : ‖L‖ ≤ √(a^2+b^2) := by
      apply L.opNorm_le_bound (by positivity)
      intro v
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt ha,sq_coords,Real.norm_eq_abs,sq_abs,he]
      nlinarith only [sq_nonneg (a * Y v - b * X v)]
    exact (pow_le_pow_left₀ (by positivity) H 2).trans_eq (Real.sq_sqrt ha)
  · have H := L.le_opNorm (xy a b)
    rw [he, Real.norm_eq_abs] at H
    change |a*a + b*b| ≤ _ at H
    rw [← sq,← sq,abs_of_nonneg ha] at H
    have e : ‖xy a b‖^2 = a^2+b^2 := sq_coords _
    have ht := pow_le_pow_left₀ ha H 2
    rw [mul_pow,e] at ht
    rcases ha.eq_or_lt with h|h
    · rw [← h]
      positivity
    rw [sq (a^2+b^2)] at ht
    exact le_of_mul_le_mul_right ht h

theorem first (hg : ContDiff ℝ ∞ g) (z : E) :
    D (bump g) 1 z ^ 2 = prod (deriv g) g z ^ 2 + prod g (deriv g) z ^ 2 := by
  rw [D,norm_iteratedFDeriv_one]
  refine linear_sq _ fun v => ?_
  have h0 := (contDiff_infty_iff_deriv.mp hg).1
  rw [bump, (dprod h0 h0 z).fderiv, add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,add_comm]

end Plane

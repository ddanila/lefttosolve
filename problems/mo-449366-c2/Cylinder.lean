import Dimensions

/-!
Extending a test on the line to a long strip in the plane.
The derivative along the first coordinate bounds the norm below.
A recurrence adds just one error term from the transverse derivative.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2

variable {g h : ℝ → ℝ} {f : E → ℝ} {p : ℝ}

def Q (p : ℝ) (f : E → ℝ) (j : ℕ) := lpNorm (D f j) (ENNReal.ofReal p) volume

theorem mem_any (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (j : ℕ) (p : ℝ) :
    MemLp (D f j) (ENNReal.ofReal p) volume :=
  (cont hf j).memLp_of_hasCompactSupport (supp hs j)

theorem one_X : ‖X‖ = 1 := by
  have H := linear_sq (a := 1) (b := 0) X (by simp)
  have h : 0 ≤ ‖X‖ := norm_nonneg _
  nlinarith

theorem one_Y : ‖Y‖ = 1 := by
  have H := linear_sq (a := 0) (b := 1) Y (by simp)
  have h : 0 ≤ ‖Y‖ := norm_nonneg _
  nlinarith

theorem bound_coord (hf : ContDiff ℝ ∞ f) {L : E →L[ℝ] ℝ} (hL : ‖L‖ = 1)
    (j : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ j (fun z => f z • L) z‖ ≤ D f j z := by
  have H := (ContinuousLinearMap.toSpanSingleton ℝ L).norm_iteratedFDeriv_comp_left
    (x := z) (contDiff_infty.mp hf j).contDiffAt le_rfl
  rw [ContinuousLinearMap.norm_toSpanSingleton,hL,one_mul] at H
  exact H

theorem bounds (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (j : ℕ) (z : E) :
    D (prod (deriv g) h) j z ≤ D (prod g h) (j+1) z ∧
    D (prod g h) (j+1) z ≤ D (prod (deriv g) h) j z + D (prod g (deriv h)) j z := by
  obtain ⟨hg',dg⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨hh',dh⟩ := contDiff_infty_iff_deriv.mp hh
  have h1 := smooth dg hh
  have h2 := smooth hg dh
  simp only [D, ← norm_iteratedFDeriv_fderiv (n := j)]
  constructor
  · have hc : ContDiff ℝ ∞ (fderiv ℝ (prod g h)) := (smooth hg hh).fderiv_right (by simp)
    have H := norm_iteratedFDeriv_clm_apply_const (x := z) (c := xy 1 0)
      (contDiff_infty.mp hc j).contDiffAt le_rfl
    have hz : ‖xy 1 0‖ = 1 := by
      have u := sq_coords (xy 1 0)
      change _ = (1:ℝ)^2 + (0:ℝ)^2 at u
      nlinarith [norm_nonneg (xy 1 0)]
    have he : (fun y => fderiv ℝ (prod g h) y (xy 1 0)) = prod (deriv g) h := by
      funext y
      rw [(dprod hg' hh' y).fderiv,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      change _ * 0 + _ * 1 = _
      ring
    rwa [hz,one_mul,he] at H
  · let dx (y : E) := prod (deriv g) h y • X
    let dy (y : E) := prod g (deriv h) y • Y
    have A : ContDiff ℝ ∞ dx := h1.smul contDiff_const
    have B : ContDiff ℝ ∞ dy := h2.smul contDiff_const
    have he : fderiv ℝ (prod g h) = dy + dx := funext fun y => (dprod hg' hh' y).fderiv
    rw [he,add_comm dy,iteratedFDeriv_add (contDiff_infty.mp A j) (contDiff_infty.mp B j),
      Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (bound_coord h1 one_X j z) (bound_coord h2 one_Y j z))

theorem Q_bounds (hp : 1 ≤ p) (hg : ContDiff ℝ ∞ g) (gs : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (j : ℕ) :
    Q p (prod (deriv g) h) j ≤ Q p (prod g h) (j+1) ∧
    Q p (prod g h) (j+1) ≤ Q p (prod (deriv g) h) j + Q p (prod g (deriv h)) j := by
  have a := mem_any (smooth hg hh) (compact gs hs) (j+1) p
  have b := mem_any (smooth (contDiff_infty_iff_deriv.mp hg).2 hh) (compact gs.deriv hs) j p
  have c := mem_any (smooth hg (contDiff_infty_iff_deriv.mp hh).2) (compact gs hs.deriv) j p
  constructor
  · refine lpNorm_mono_real a fun z => ?_
    simpa only [D,norm_norm] using (bounds hg hh j z).1
  · refine le_trans (lpNorm_mono_real (b.add c) fun z => ?_) (lpNorm_add_le b
      (ENNReal.one_le_ofReal.mpr hp))
    simpa only [Pi.add_apply,D,norm_norm] using (bounds hg hh j z).2

theorem Q_base (hp : 0 < p) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    Q p (prod g h) 0 = N p g 0 * N p h 0 := by
  have he : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hg0 : 0 ≤ N p g 0 := lpNorm_nonneg
  have hh0 : 0 ≤ N p h 0 := lpNorm_nonneg
  apply (Real.rpow_left_inj (by exact lpNorm_nonneg) (mul_nonneg hg0 hh0) hp.ne').mp
  rw [Real.mul_rpow hg0 hh0, norm_power hp hg,norm_power hp hh,iteratedDeriv_zero,
    iteratedDeriv_zero,Q,lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top (cont (smooth hg hh) 0).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,Real.rpow_inv_rpow (by positivity) hp.ne',
    ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp he]
  simp only [D,abs_abs,norm_iteratedFDeriv_zero,prod,Real.norm_eq_abs,abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact integral_prod_mul (μ := volume) (ν := volume) (fun x => |g x|^p) (fun x => |h x|^p)

end Plane

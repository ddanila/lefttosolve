import Rectangles
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

variable {u : E → ℝ} {a b c d : ℝ}

def supportBox (n l : ℕ) := {z : E | X z ∈ Icc (-1:ℝ) (yrange l) ∧ Y z ∈ Icc (-1:ℝ) (yrange n)}

theorem inside (u : E → ℝ) (n l : ℕ) : tsupport (box u n l) ⊆ supportBox n l := by
  apply closure_minimal
  · intro z hz
    obtain ⟨hl,hn⟩ := ne_zero_and_ne_zero_of_mul
      (show flat l (X z) * (flat n (Y z) * u z) ≠ 0 from hz)
    exact ⟨clip_support l (fun _ => 1) (subset_tsupport _ hl),
      clip_support n (fun _ => 1) (subset_tsupport _ (left_ne_zero_of_mul hn))⟩
  · exact (isClosed_Icc.preimage X.continuous).inter (isClosed_Icc.preimage Y.continuous)

theorem box_compact (u : E → ℝ) (n l : ℕ) : HasCompactSupport (box u n l) := by
  have H := compact (flat_compact l) (flat_compact n)
  have he : box u n l = Plane.prod (flat l) (flat n) * u := by
    funext z
    rw [box,cut,cut,Pi.mul_apply,Plane.prod,mul_assoc]
  rw [he]
  exact H.mul_right

theorem box_smooth (hu : ContDiff ℝ ∞ u) (n l : ℕ) : ContDiff ℝ ∞ (box u n l) :=
  cut_smooth (cut_smooth hu Y n) X l

theorem flat_mass (hu : ContDiff ℝ ∞ u) (n l k : ℕ) :
    nrm (box u n l) k ^ 2 =
      ∫ y in (-1:ℝ)..yrange n, ∫ x in (-1:ℝ)..yrange l, den (box u n l) k (xy x y) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  have he : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × ℝ)) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let f := box u n l
  let S := Icc (-1:ℝ) (yrange l) ×ˢ Icc (-1:ℝ) (yrange n)
  let W (p : ℝ × ℝ) := den f k (xy p.1 p.2)
  have hf := box_smooth hu n l
  have hw : Continuous W := (den_cont hf k).comp xy_cont
  have hz (x : ℝ × ℝ) (hx : x ∉ S) : W x = 0 := by
    have hh : iteratedFDeriv ℝ k f (xy x.1 x.2) = 0 := by
      by_contra ht
      exact hx (inside u n l (tsupport_iteratedFDeriv_subset k (subset_tsupport _ ht)))
    simp [W,den,D,hh]
  have hi : IntegrableOn W S (volume.prod volume) := by
    have hu' : IntegrableOn W (Icc (-1,-1) (yrange l,yrange n)) (volume.prod volume) :=
      hw.integrableOn_Icc
    exact hu'.mono_set fun _ hx => ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2,hx.2.2⟩
  rw [sq_nrm hf,← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp he]
  change (∫ x, W x ∂volume.prod volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, setIntegral_prod W hi,
    ← swap (g := fun x y => den (box u n l) k (xy x y)) hw (yrange_ge l) (yrange_ge n)]
  simp only [intervalIntegral.integral_of_le (yrange_ge l),
    intervalIntegral.integral_of_le (yrange_ge n), integral_Icc_eq_integral_Ioc]
  rfl

theorem boxes (K B : ℕ) (t : ℝ) (n k : ℕ) :
    Tendsto (fun l : ℕ => nrm (box (waves K B t) n l) k ^ 2 / l)
      atTop (𝓝 (row (waves K B t) n k)) := by
  have H := axis_limit (cut_smooth (waves_smooth K B t) Y n) (x_periodic K B t n)
    (M := X) rfl (r := fun y x => xy x y) yx_cont (fun _ _ => rfl) step_x (-1) (yrange n) k
  have hc := (den_cont (cut_smooth (waves_smooth K B t) Y n) k).comp xy_cont
  rw [row,swap (g := fun x y => den (cut Y n (waves K B t)) k (xy x y)) hc
    per_pos.le (yrange_ge n)]
  apply H.congr
  intro l
  rw [flat_mass (waves_smooth K B t)]
  rfl

end Tilt

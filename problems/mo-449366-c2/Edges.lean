import Choose
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Two-stage transfer from the torus. First taper in the Y direction
and integrate on a period in X. Then keep a long run in X.
A common identity handles the interiors and the two edges along
either coordinate, with the other coordinate held fixed.
-/

def cut (L : E →L[ℝ] ℝ) (n : ℕ) (u : E → ℝ) (z : E) := flat n (L z) * u z
def low (L : E →L[ℝ] ℝ) (u : E → ℝ) (z : E) := smoothTransition (L z + 1) * u z
def high (L : E →L[ℝ] ℝ) (u : E → ℝ) (z : E) := smoothTransition (1 - L z) * u z
def den (u : E → ℝ) (k : ℕ) (z : E) := (D u k z)^2
def ends (L : E →L[ℝ] ℝ) (u : E → ℝ) (k : ℕ) (r : ℝ → E) :=
  (∫ x in (-1:ℝ)..0, den (low L u) k (r x)) +
  ∫ x in (0:ℝ)..1, den (high L u) k (r x)

variable {u : E → ℝ} {M : E →L[ℝ] ℝ} {v : E} {r : ℝ → E}

theorem cut_smooth (hu : ContDiff ℝ ∞ u) (M : E →L[ℝ] ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (cut M n u) := ((flat_smooth n).comp M.contDiff).mul hu

theorem low_smooth (hu : ContDiff ℝ ∞ u) (M : E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (low M u) :=
  (smoothTransition.contDiff.comp (M.contDiff.add contDiff_const)).mul hu
theorem high_smooth (hu : ContDiff ℝ ∞ u) (M : E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (high M u) :=
  (smoothTransition.contDiff.comp (contDiff_const.sub M.contDiff)).mul hu

theorem den_cont (hu : ContDiff ℝ ∞ u) (k : ℕ) : Continuous (den u k) :=
  (cont hu k).pow 2

theorem same {g : E → ℝ} {z : E} (h : u =ᶠ[𝓝 z] g) (k : ℕ) :
    den u k z = den g k z := by
  rw [den,den,D,D,(h.iteratedFDeriv ℝ k).eq_of_nhds]

theorem shift (u : E → ℝ) (k : ℕ) (v z : E) :
    den (fun y => u (y+v)) k z = den u k (z+v) := by
  rw [den,den,D,D,iteratedFDeriv_comp_add_right]

theorem per_den (hu : Function.Periodic u v) (k : ℕ) :
    Function.Periodic (den u k) v := by
  intro z
  rw [← shift, show (fun y => u (y+v)) = u from funext hu]

theorem pieces (hu : Function.Periodic u v) (hv : M v = period)
    (n k : ℕ) (z : E) :
    (M z ∈ Ioo (-1:ℝ) 0 → den (cut M n u) k z = den (low M u) k z) ∧
    (M z ∈ Ioo 0 (ExactMidpoint.length n) → den (cut M n u) k z = den u k z) ∧
    (M z ∈ Ioo (ExactMidpoint.length n) (ExactMidpoint.length n+1) →
      den (cut M n u) k z = den (high M u) k (z+ -(n • v))) := by
  have H (a b : ℝ) (hz : M z ∈ Ioo a b) : ∀ᶠ y in 𝓝 z, M y ∈ Ioo a b :=
    M.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hz)
  refine ⟨fun hz => same ?_ k,fun hz => same ?_ k,fun hz => ?_⟩
  · filter_upwards [H _ _ hz] with y hy
    rw [cut,flat,clip_left (fun _ => 1) n hy,leftEnd,mul_one,low]
  · filter_upwards [H _ _ hz] with y hy
    rw [cut,flat,clip_middle (fun _ => 1) n hy,one_mul]
  · rw [← shift]
    apply same
    filter_upwards [H _ _ hz] with y hy
    have e : M (y+ -(n • v)) = M y - ExactMidpoint.length n := by
      rw [map_add,map_neg,map_nsmul,hv,nsmul_eq_mul,sub_eq_add_neg]
      rfl
    have hu' := (hu.nsmul n).neg y
    rw [cut,flat,clip_right (g := fun _ => 1) (fun _ => rfl) n hy]
    dsimp only
    rw [rightEnd,mul_one,high,e,hu']

theorem axis (hc : ContDiff ℝ ∞ u) (hu : Function.Periodic u v) (hv : M v = period)
    (hr : Continuous r) (he : ∀ x, M (r x) = x)
    (hstep : ∀ x, r (x+period) = r x + v) (n k : ℕ) :
    (∫ x in (-1:ℝ)..ExactMidpoint.length n+1, den (cut M n u) k (r x)) =
      (n:ℝ) * (∫ x in (0:ℝ)..period, den u k (r x)) + ends M u k r := by
  have shift' (l : ℕ) (x : ℝ) : r (x+ExactMidpoint.length l) = r x + l • v := by
    induction l with
    | zero => simp [ExactMidpoint.length]
    | succ l ih =>
      rw [show ExactMidpoint.length (l+1) = ExactMidpoint.length l + period by
        unfold ExactMidpoint.length period; push_cast; ring,← add_assoc,hstep,ih,succ_nsmul,add_assoc]
  have hl := length_nonneg n
  let L := ExactMidpoint.length n
  have it (a b : ℝ) := ((den_cont (cut_smooth hc M n) k).comp hr).intervalIntegrable
    (μ := volume) a b
  have h1 : (∫ x in (-1:ℝ)..0, den (cut M n u) k (r x)) =
      ∫ x in (-1:ℝ)..0, den (low M u) k (r x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    exact fun x hx => (pieces hu hv n k (r x)).1 (by rwa [he])
  have h2 : (∫ x in (0:ℝ)..L, den (cut M n u) k (r x)) =
      n * (∫ x in (0:ℝ)..period, den u k (r x)) := by
    have hu0 : Function.Periodic (fun x => den u k (r x)) period := by
      intro x
      dsimp only
      rw [hstep,per_den hu k (r x)]
    have hi := hu0.intervalIntegral_add_zsmul_eq n 0
      (fun a b => ((den_cont hc k).comp hr).intervalIntegrable _ _)
    simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at hi
    refine Eq.trans ?_ hi
    apply intervalIntegral.integral_congr_Ioo_of_le hl
    exact fun x hx => (pieces hu hv n k (r x)).2.1 (by rwa [he])
  have h3 : (∫ x in L..L+1, den (cut M n u) k (r x)) =
      ∫ x in (0:ℝ)..1, den (high M u) k (r x) := by
    have hz : (∫ x in L..L+1, den (cut M n u) k (r x)) =
        ∫ x in L..L+1, den (high M u) k (r (x-L)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      dsimp only
      rw [(pieces hu hv n k (r x)).2.2 (by rw [he]; exact hx)]
      have e := shift' n (x-L)
      rw [show x-L+ExactMidpoint.length n = x from sub_add_cancel _ _] at e
      rw [e,add_neg_cancel_right]
    rw [hz, intervalIntegral.integral_comp_sub_right (fun x => den (high M u) k (r x)) L,
      sub_self,add_sub_cancel_left]
  change (∫ x in (-1:ℝ)..L+1, den (cut M n u) k (r x)) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun x => den (cut M n u) k (r x))
      (it (-1) 0) (it 0 (L+1)),
    ← intervalIntegral.integral_add_adjacent_intervals (f := fun x => den (cut M n u) k (r x))
      (it 0 L) (it L (L+1)),h1,h2,h3,ends]
  ring

end Tilt

import Upper
import Peaks

/-!
One tent built from the same rounded positive part as the MO 449366
counterexample. Its half-width is L. The four endpoint and variation
estimates below will be used to join arbitrarily many such tents.
-/

open MeasureTheory Set Real TwoPeaks
open scoped ContDiff
namespace SharpL1
noncomputable section

def tent (L x : ℝ) := ramp x - 2 * ramp (x-L) + ramp (x-2*L)
def grad (L x : ℝ) := smoothTransition x - 2 * smoothTransition (x-L) + smoothTransition (x-2*L)
def bend (L x : ℝ) := bump 0 x - 2 * bump L x + bump (2*L) x

theorem tent_smooth (L : ℝ) : ContDiff ℝ ∞ (tent L) := by
  unfold tent
  have hc := ramp_smooth
  fun_prop

theorem grad_eq (L : ℝ) : deriv (tent L) = grad L := by
  funext x
  exact (((ramp_deriv x).sub ((ramp_shift L x).const_mul 2)).add (ramp_shift (2*L) x)).deriv

theorem grad_cont (L : ℝ) : Continuous (grad L) := by
  rw [← grad_eq]
  exact (contDiff_infty_iff_deriv.mp (tent_smooth L)).2.continuous

theorem bend_eq (L : ℝ) : deriv (grad L) = bend L := by
  funext x
  unfold bend bump
  rw [sub_zero]
  have h := shift_deriv _ trans_diff
  exact ((((trans_diff x).hasDerivAt).sub ((h L x).const_mul 2)).add (h (2*L) x)).deriv

variable {L : ℝ}

theorem tent_left (hl : 1 ≤ L) {x : ℝ} (hx : x ≤ 0) : tent L x = 0 := by
  unfold tent
  rw [ramp_zero hx, ramp_zero (show x - L ≤ 0 by linarith),
    ramp_zero (show x - 2*L ≤ 0 by linarith)]
  ring

theorem grad_left (hl : 1 ≤ L) {x : ℝ} (hx : x ≤ 0) : grad L x = 0 := by
  unfold grad
  rw [smoothTransition.zero_of_nonpos hx,
    smoothTransition.zero_of_nonpos (show x-L ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show x-2*L ≤ 0 by linarith)]
  ring

theorem tent_right (hl : 1 ≤ L) {x : ℝ} (hx : 2*L+1 ≤ x) : tent L x = 0 := by
  unfold tent
  rw [ramp_linear (show 1 ≤ x by linarith), ramp_linear (show 1 ≤ x-L by linarith),
    ramp_linear (show 1 ≤ x-2*L by linarith)]
  ring

theorem tent_compact (hl : 1 ≤ L) : HasCompactSupport (tent L) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc 0 (2*L+1)) isCompact_Icc
  intro x hx
  exact ⟨le_of_not_gt fun h => hx (tent_left hl h.le),
    le_of_not_gt fun h => hx (tent_right hl h.le)⟩

theorem grad_compact (hl : 1 ≤ L) : HasCompactSupport (grad L) := by
  rw [← grad_eq]
  exact (tent_compact hl).deriv

theorem on_interval {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∉ Ioc a b, g x = 0) : mass g = ∫ x in a..b, |g x| := by
  unfold mass
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [h x hx,abs_zero]).symm

theorem grad_tail (hl : 1 ≤ L) {x : ℝ} (hx : 2*L ≤ x) :
    |grad L x| ≤ 1 ∧ (2*L+1 ≤ x → grad L x = 0) := by
  unfold grad
  rw [smoothTransition.one_of_one_le (show 1 ≤ x by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ x-L by linarith)]
  constructor
  · rw [abs_le]
    constructor <;> linarith [smoothTransition.nonneg (x-2*L),smoothTransition.le_one (x-2*L)]
  · intro h
    rw [smoothTransition.one_of_one_le (show 1 ≤ x-2*L by linarith)]
    ring

theorem tent_edges (hl : 1 ≤ L) : L-1 ≤ tent L L ∧ tent L (2*L) ≤ 1 := by
  have h := ramp_bounds (show 0 ≤ L by linarith)
  unfold tent
  rw [ramp_zero (show L-L ≤ 0 by linarith), ramp_zero (show L-2*L ≤ 0 by linarith),
    ramp_zero (show 2*L-2*L ≤ 0 by linarith), ramp_linear (show 1 ≤ 2*L by linarith),
    show 2*L-L = L by ring]
  constructor
  · linarith [h.1]
  · rw [ramp_linear hl]
    linarith [(ramp_bounds (show (0:ℝ) ≤ 1 by norm_num)).1]

theorem grad_first (hl : 1 ≤ L) :
    2*L-3 ≤ ∫ x in (0:ℝ)..2*L, |grad L x| := by
  have v := fun {a b : ℝ} (h : a ≤ b) => variation (tent_smooth L) (grad_cont L) (grad_eq L) h
  have h1 := (le_abs_self _).trans (v (show 0 ≤ L by linarith))
  have h2 := (neg_le_abs _).trans (v (show L ≤ 2*L by linarith))
  rw [← TwoPeaks.split (grad_cont L) 0 L (2*L)]
  linarith only [h1,h2,(tent_edges hl).1,(tent_edges hl).2, tent_left hl le_rfl]

theorem grad_lower (hl : 1 ≤ L) : 2*L-3 ≤ mass (grad L) := by
  rw [on_interval (show (0:ℝ) ≤ 2*L+1 by linarith) (by
    intro x h
    by_cases hx : 0 < x
    · have h' : 2*L+1 ≤ x := le_of_not_gt fun h' => h ⟨hx,h'.le⟩
      exact (grad_tail hl (by linarith : 2*L ≤ x)).2 h'
    exact grad_left hl (not_lt.mp hx))]
  rw [← TwoPeaks.split (grad_cont L) 0 (2*L) (2*L+1)]
  exact (grad_first hl).trans (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)))

theorem height0 (hl : 1 ≤ L) {x : ℝ} (hx : x ∈ Icc 0 L) : |tent L x| ≤ x + 1 := by
  unfold tent
  rw [ramp_zero (show x-L ≤ 0 by linarith [hx.2]),
    ramp_zero (show x-2*L ≤ 0 by linarith [hx.2])]
  rw [abs_le]
  constructor <;> linarith [hx.1,(ramp_bounds hx.1).1,(ramp_bounds hx.1).2]

theorem height1 (hl : 1 ≤ L) {x : ℝ} (hx : x ∈ Icc L (2*L+1)) :
    |tent L x| ≤ 2*L+4-x := by
  unfold tent
  obtain ⟨h0,h1⟩ := ramp_bounds (show 0 ≤ x by linarith [hx.1])
  obtain ⟨h2,h3⟩ := ramp_bounds (show 0 ≤ x-L by linarith [hx.1])
  have he : 0 ≤ ramp (x-2*L) ∧ ramp (x-2*L) ≤ 1 := by
    rcases le_total (x-2*L) 0 with h|h
    · rw [ramp_zero h]
      norm_num
    exact ⟨intervalIntegral.integral_nonneg h (fun t _ => smoothTransition.nonneg t),
      (ramp_bounds h).2.trans (by linarith [hx.2])⟩
  rw [abs_le]
  constructor <;> linarith [he.1,he.2,hx.2]

theorem tent_upper (hl : 1 ≤ L) : mass (tent L) ≤ L*(L+10) := by
  have z : 0 ≤ L := by linarith
  have s : L ≤ 2*L+1 := by linarith
  have hc := (tent_smooth L).continuous
  have hh (x : ℝ) (hx : x ∉ Ioc 0 (2*L+1)) : tent L x = 0 := by
    by_cases h : 0 < x
    · exact tent_right hl (le_of_not_gt fun h' => hx ⟨h,h'.le⟩)
    exact tent_left hl (not_lt.mp h)
  rw [on_interval (z.trans s) hh, ← TwoPeaks.split hc 0 L (2*L+1)]
  have it (a b : ℝ) : IntervalIntegrable (fun x => x) volume a b :=
    continuous_id.intervalIntegrable _ _
  have ct (c a b : ℝ) : IntervalIntegrable (fun _ => c) volume a b :=
    continuous_const.intervalIntegrable _ _
  have h0 := intervalIntegral.integral_mono_on (g := fun x => x+1)
    z (hc.abs.intervalIntegrable (μ := volume) _ _) ((it _ _).add (ct _ _ _))
      (fun _ hx => height0 hl hx)
  have h1 := intervalIntegral.integral_mono_on (g := fun x => 2*L+4-x)
    s (hc.abs.intervalIntegrable (μ := volume) _ _) ((ct _ _ _).sub (it _ _))
      (fun _ hx => height1 hl hx)
  rw [intervalIntegral.integral_add (it _ _) (ct _ _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at h0
  rw [intervalIntegral.integral_sub (ct _ _ _) (it _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith only [h0,h1,hl]

/-- The transition and its derivative vanish strictly to the left of zero. -/
theorem end_support : tsupport smoothTransition ⊆ Ici (0:ℝ) := by
  apply closure_minimal _ isClosed_Ici
  intro x hx
  exact le_of_not_gt fun h => hx (smoothTransition.zero_of_nonpos h.le)

theorem bump_zero (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : bump 0 x = 0 := by
  unfold bump
  rw [sub_zero]
  by_contra ht
  have hx0 : 0 ≤ x := end_support (support_deriv_subset ht)
  have he : deriv (fun z => smoothTransition z - 1) x = deriv smoothTransition x := by
    exact deriv_sub_const _
  have hs : tsupport (fun z => smoothTransition z - 1) ⊆ Iic (1:ℝ) := by
    apply closure_minimal _ isClosed_Iic
    intro z hz
    exact le_of_not_gt fun h =>
      hz (sub_eq_zero.mpr (smoothTransition.one_of_one_le h.le))
  exact hx ⟨hx0, hs (support_deriv_subset (show x ∈ Function.support
    (deriv (fun z => smoothTransition z - 1)) from fun h => ht (he.symm.trans h)))⟩

theorem bump_at_origin : Integrable (bump 0) ∧ mass (bump 0) = 1 := by
  have hs : HasCompactSupport (bump 0) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (0:ℝ) 1) isCompact_Icc
    intro x hx
    by_contra hn
    exact hx (bump_zero x hn)
  refine ⟨(bump_cont 0).integrable_of_hasCompactSupport hs, ?_⟩
  have he : (fun x => |bump 0 x|) = bump 0 := funext fun _ =>
    abs_of_nonneg smoothTransition.monotone.deriv_nonneg
  unfold mass
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero bump_zero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f := fun t => smoothTransition (t - 0))
    (f' := bump 0) (fun x _ => shift_deriv _ trans_diff 0 x)
    ((bump_cont 0).intervalIntegrable _ _)
  simpa using H

theorem bump_shift (a : ℝ) : Integrable (bump a) ∧ mass (bump a) = 1 := by
  have h : bump a = fun x => bump 0 (x-a) := by
    funext x
    simp only [bump,sub_zero]
  rw [h]
  refine ⟨bump_at_origin.1.comp_sub_right _, ?_⟩
  unfold mass
  rw [integral_sub_right_eq_self (fun x => |bump 0 x|)]
  exact bump_at_origin.2

end
end SharpL1

import Variation

/-!
Test a real-line inequality on a periodic function. Keep n full periods
and a transition of fixed length at each end. The error in the integral
of each derivative power is independent of n.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint

def energy (p : ℝ) (g : ℝ → ℝ) := ∫ x, |g x| ^ p
def length (n : ℕ) := (n:ℝ)*(2*π)
def clip (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  smoothTransition (x+1) * smoothTransition (length n+1-x) * g x
def leftEnd (g : ℝ → ℝ) (x : ℝ) := smoothTransition (x+1) * g x
def rightEnd (g : ℝ → ℝ) (x : ℝ) := smoothTransition (1-x) * g x
def density (p : ℝ) (j : ℕ) (g : ℝ → ℝ) (x : ℝ) := |iteratedDeriv j g x| ^ p
def edge (p : ℝ) (j : ℕ) (g : ℝ → ℝ) :=
  (∫ x in (-1:ℝ)..0, density p j (leftEnd g) x) +
  ∫ x in (0:ℝ)..1, density p j (rightEnd g) x

variable {p : ℝ} {g : ℝ → ℝ}

theorem length_nonneg (n : ℕ) : 0 ≤ length n := by unfold length; positivity

theorem clip_smooth (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ ∞ (clip n g) := by
  have hc : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold clip
  fun_prop

theorem clip_support (n : ℕ) (g : ℝ → ℝ) :
    tsupport (clip n g) ⊆ Icc (-1:ℝ) (length n+1) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · apply le_of_not_gt
    intro ht
    apply hx
    rw [clip,smoothTransition.zero_of_nonpos (show x+1 ≤ 0 by linarith),zero_mul,zero_mul]
  · apply le_of_not_gt
    intro ht
    apply hx
    rw [clip,smoothTransition.zero_of_nonpos (show length n+1-x ≤ 0 by linarith),mul_zero,zero_mul]

theorem clip_compact (n : ℕ) (g : ℝ → ℝ) : HasCompactSupport (clip n g) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (clip_support n g))

theorem support_iter (f : ℝ → ℝ) (j : ℕ) : tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem periodic_length (hg : Function.Periodic g (2*π)) (n : ℕ) (x : ℝ) :
    g (x - length n) = g x := by
  have h := hg.nsmul n (x - length n)
  rw [nsmul_eq_mul, ← show length n = n * (2*π) from rfl, sub_add_cancel] at h
  exact h.symm

theorem periodic_deriv (hg : Function.Periodic g (2*π)) (j : ℕ) :
    Function.Periodic (iteratedDeriv j g) (2*π) := by
  have h := iteratedDeriv_comp_add_const j g (2*π)
  rw [show (fun x => g (x+2*π)) = g from funext hg] at h
  exact fun x => congrFun h.symm x

theorem dens_cont (hp : 0 < p) (hc : ContDiff ℝ ∞ g) (j : ℕ) : Continuous (density p j g) :=
  ((contDiff_infty.mp hc j).continuous_iteratedDeriv j le_rfl).abs.rpow_const
    (fun _ => Or.inr hp.le)

theorem clip_middle (g : ℝ → ℝ) (n : ℕ) :
    EqOn (clip n g) g (Ioo 0 (length n)) := by
  intro x hx
  rw [clip,smoothTransition.one_of_one_le (show 1 ≤ x+1 by linarith [hx.1]),
    smoothTransition.one_of_one_le (show 1 ≤ length n+1-x by linarith [hx.2]),one_mul,one_mul]

theorem clip_left (g : ℝ → ℝ) (n : ℕ) :
    EqOn (clip n g) (leftEnd g) (Ioo (-1:ℝ) 0) := by
  intro x hx
  rw [clip, leftEnd,smoothTransition.one_of_one_le
    (show 1 ≤ length n+1-x by linarith [hx.2,length_nonneg n]),mul_one]

theorem clip_right (hg : Function.Periodic g (2*π)) (n : ℕ) :
    EqOn (clip n g) (fun x => rightEnd g (x - length n)) (Ioo (length n) (length n+1)) := by
  intro x hx
  simp only [clip,rightEnd,periodic_length hg n,
    smoothTransition.one_of_one_le (show 1 ≤ x+1 by linarith [hx.1,length_nonneg n]),one_mul,
    show 1 - (x - length n) = length n + 1 - x by ring]

theorem same {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b)) (j : ℕ) :
    (∫ x in a..b, density p j f x) = ∫ x in a..b, density p j g x := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  rw [density,density,h.iteratedDeriv_of_isOpen isOpen_Ioo j hx]

theorem many_periods (hp : 0 < p) (hc : ContDiff ℝ ∞ g) (hg : Function.Periodic g (2*π))
    (j n : ℕ) :
    (∫ x in (0:ℝ)..length n, density p j g x) = n * moment p (iteratedDeriv j g) := by
  have hd : Function.Periodic (density p j g) (2*π) := fun x => by
    rw [density,density,periodic_deriv hg j x]
  have h := hd.intervalIntegral_add_zsmul_eq n 0
    (fun _ _ => (dens_cont hp hc j).intervalIntegrable _ _)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at h
  exact h

theorem clip_energy (hp : 0 < p) (hc : ContDiff ℝ ∞ g) (hg : Function.Periodic g (2*π))
    (j n : ℕ) :
    energy p (iteratedDeriv j (clip n g)) =
      n * moment p (iteratedDeriv j g) + edge p j g := by
  have hl := length_nonneg n
  have hh (x : ℝ) (hx : x ∉ Icc (-1:ℝ) (length n+1)) :
      density p j (clip n g) x = 0 := by
    have hz : iteratedDeriv j (clip n g) x = 0 := by
      by_contra ht
      exact hx (clip_support n g (support_iter _ j (subset_tsupport _ ht)))
    rw [density,hz,abs_zero, Real.zero_rpow hp.ne']
  change (∫ x, density p j (clip n g) x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (-1:ℝ) ≤ length n+1 by linarith)]
  have it (a b : ℝ) := (dens_cont hp (clip_smooth hc n) j).intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (it (-1) 0) (it 0 (length n+1)),
    ← intervalIntegral.integral_add_adjacent_intervals (it 0 (length n)) (it (length n) (length n+1)),
    same (by norm_num) (clip_left g n) j,same hl (clip_middle g n) j,
    same (by linarith) (clip_right hg n) j,many_periods hp hc hg j n]
  have hr : density p j (fun x => rightEnd g (x - length n)) =
      fun x => density p j (rightEnd g) (x - length n) := by
    funext x
    simp only [density,iteratedDeriv_comp_sub_const]
  rw [hr,intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left]
  unfold edge
  ring

theorem limit (hp : 0 < p) (hc : ContDiff ℝ ∞ g) (hg : Function.Periodic g (2*π))
    (j : ℕ) :
    Tendsto (fun n : ℕ => energy p (iteratedDeriv j (clip n g)) / n)
      atTop (𝓝 (moment p (iteratedDeriv j g))) := by
  have H := (tendsto_const_nhds (x := moment p (iteratedDeriv j g))).add
    ((tendsto_const_nhds (x := edge p j g)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [clip_energy hp hc hg, add_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

def OnLine (p : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    energy p (deriv f)^2 ≤ energy p f * energy p (deriv (deriv f))

theorem test_periodic (hp : 0 < p) (h : OnLine p)
    (hc : ContDiff ℝ ∞ g) (hg : Function.Periodic g (2*π)) :
    moment p (deriv g)^2 ≤ moment p g * moment p (deriv (deriv g)) := by
  have hl := limit hp hc hg
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h0 h1 h2
  apply le_of_tendsto_of_tendsto (h1.pow 2) (h0.mul h2)
  refine Eventually.of_forall fun n => ?_
  dsimp
  rw [div_pow,div_mul_div_comm, ← sq (n:ℝ)]
  apply div_le_div_of_nonneg_right (h _ (clip_smooth hc n) (clip_compact n _)) (sq_nonneg _)

theorem necessary (hp : 1 < p) (h : OnLine p) : p = 2 := by
  apply obstruction hp.le
  intro t
  have H := test_periodic (by linarith : 0 < p) h (signal_smooth t) (signal_periodic t)
  rw [moment_first, moment_second] at H
  exact H

end ExactMidpoint

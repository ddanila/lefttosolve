import Integrate

/-!
For a product of two long, smoothly cut-off cosines, the loss from the
operator norm grows quadratically with the number of periods.
The boundary terms grow only linearly.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2

def gain := moment 2 (margin (signal 0))

theorem gain_pos : 0 < gain := by
  have h : (0:ℝ) < 2*π := by positivity
  unfold gain moment
  apply intervalIntegral.integral_pos h
    ((margin_cont (signal_smooth 0)).abs.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn
  · intro x _
    positivity
  · refine ⟨0,left_mem_Icc.mpr h.le,?_⟩
    rw [margin,signal_second]
    simp [signal_deriv,signal_eq]

theorem collected (n : ℕ) : (n:ℝ)*gain ≤ energy 2 (margin (wave 0 n)) := by
  let L := ExactMidpoint.length n
  let s := signal 0
  let f := wave 0 n
  let q (g : ℝ → ℝ) (x : ℝ) := |margin g x| ^ (2:ℝ)
  have hc : Continuous (q s) :=
    (margin_cont (signal_smooth 0)).abs.rpow_const (fun _ => Or.inr (by norm_num))
  have hd : Function.Periodic (q s) (2*π) := by
    intro x
    unfold q s margin
    rw [signal_second,signal_deriv]
    simp only [zero_mul,mul_zero,sub_zero,sin_add_two_pi,signal_periodic 0 x]
  have h := hd.intervalIntegral_add_zsmul_eq n 0
    (fun _ _ => hc.intervalIntegrable (μ := volume) _ _)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at h
  have he : (∫ x in (0:ℝ)..L, q f x) = n*gain := by
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr_Ioo_of_le (length_nonneg n)
    intro x hx
    have H : EqOn f s (Ioo 0 L) := clip_middle s n
    have H1 := H.iteratedDeriv_of_isOpen isOpen_Ioo 1 hx
    have H2 := H.iteratedDeriv_of_isOpen isOpen_Ioo 2 hx
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at H1 H2
    unfold q margin
    rw [H hx,H1,H2]
  have hf := margin_cont (clip_smooth (signal_smooth 0) n)
  have hs := margin_support (clip_compact n s)
  have hq : Integrable (q f) := by
    simp only [q, Real.rpow_two,sq_abs]
    simp only [sq]
    exact (hf.mul hf).integrable_of_hasCompactSupport hs.mul_right
  rw [← he,intervalIntegral.integral_of_le (length_nonneg n)]
  exact setIntegral_le_integral hq (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)

theorem trend (k : ℕ) :
    Tendsto (fun n : ℕ => energy 2 (iteratedDeriv k (wave 0 n)) / n)
      atTop (𝓝 (coeff 2 0)) := by
  have h := limit (by norm_num : (0:ℝ) < 2) (signal_smooth 0) (signal_periodic 0) k
  rw [signal_moment, mul_zero] at h
  exact h

theorem wins : ∀ᶠ n in atTop,
    2 * energy 2 (wave 0 n) * energy 2 (deriv (deriv (wave 0 n))) <
    2 * energy 2 (deriv (wave 0 n))^2 + energy 2 (margin (wave 0 n))^2 := by
  have h0 := trend 0
  have h1 := trend 1
  have h2 := trend 2
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h0 h1 h2
  have h := ((h0.mul h2).const_mul 2).eventually_lt
    (((h1.pow 2).const_mul 2).add (tendsto_const_nhds (x := gain^2)))
    (by nlinarith only [sq_pos_of_pos gain_pos])
  filter_upwards [h,eventually_gt_atTop 0] with n he hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hw := pow_le_pow_left₀ (mul_nonneg hp.le gain_pos.le) (collected n) 2
  field_simp at he
  linarith only [he,hw]

theorem gap_eventually :
    ∀ᶠ n in atTop, nrm (bump (wave 0 n)) 0 * nrm (bump (wave 0 n)) 2 <
      nrm (bump (wave 0 n)) 1 ^ 2 := by
  filter_upwards [wins] with n he
  let g := wave 0 n
  have hg : ContDiff ℝ ∞ g := clip_smooth (signal_smooth 0) n
  have hs : HasCompactSupport g := clip_compact n _
  have h0 : 0 < energy 2 g := by
    simpa using nz_energy (by norm_num : (0:ℝ) < 2) hg hs (pure_ne n) 0
  have h2 : nrm (bump g) 2 ^ 2 < 4 * energy 2 (deriv g)^2 := by
    change 2 * energy 2 g * energy 2 (deriv (deriv g)) <
      2 * energy 2 (deriv g)^2 + energy 2 (margin g)^2 at he
    linarith only [he,curvature hg hs]
  apply lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _)
  rw [mul_pow,zeroth hg,gradient hg hs]
  change energy 2 g ^ 2 * nrm (bump g) 2 ^ 2 < (2 * energy 2 g * energy 2 (deriv g))^2
  linarith only [mul_lt_mul_of_pos_left h2 (sq_pos_of_pos h0)]

end Plane

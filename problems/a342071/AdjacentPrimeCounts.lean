import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Adjacent prime counts

Conditional analytic part for OEIS A342070, A342071 and A342839.
The sole analytic input is the stated special case of Dusart 2010,
Theorem 5.2. The theorem takes this bound as a hypothesis.

Partial summation and the integral comparison are adapted from
@brownjasonlee's A342070.R2 (Apache-2.0), Git blob
c8cb9340c1eef75d7c36ec77b769828a089185d0 in
https://github.com/lefttosolve2/open-math-agents.
-/

namespace AdjacentPrimeCounts

open Real MeasureTheory

/-- A consequence of https://arxiv.org/abs/1002.0442, Theorem 5.2. -/
def ThetaEstimate : Prop :=
  ∀ t : ℝ, 4000000 ≤ t → |Chebyshev.theta t - t| ≤ 0.2 * t / (Real.log t)^2

theorem invLog_integrable {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => 1/log t) volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le huv] at ht
  have hp : 1 < t := hu.trans_le ht.1
  have hpos := (Real.log_pos hp).ne'
  exact ContinuousAt.continuousWithinAt
    (continuousAt_const.div (Real.continuousAt_log (by linarith)) hpos)

private theorem invLogSq_integrable {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => 1/(log t)^2) volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le huv] at ht
  have hp : 1 < t := hu.trans_le ht.1
  have hpos := (Real.log_pos hp).ne'
  exact ContinuousAt.continuousWithinAt
    (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2) (pow_ne_zero _ hpos))

private theorem theta_integrable {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => Chebyshev.theta t/(t*(log t)^2)) volume u v := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq v).mono_set
    (Set.Icc_subset_Icc_left hu)

private theorem error_integral {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => (Chebyshev.theta t - t) / (t * (log t)^2)) volume u v ∧
    (∫ t in u..v, ((Chebyshev.theta t - t) / (t * (log t)^2))) =
      (∫ t in u..v, Chebyshev.theta t/(t*(log t)^2)) - (∫ t in u..v, 1/(log t)^2) := by
  have he (t : ℝ) (ht : t ∈ Set.uIcc u v) :
      ((Chebyshev.theta t - t) / (t * (log t)^2)) = Chebyshev.theta t/(t*(log t)^2) - 1/(log t)^2 := by
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl := Real.log_pos (by linarith [ht.1] : 1 < t)
    field_simp
  have hθ := theta_integrable hu huv
  have hq := invLogSq_integrable (by linarith) huv
  refine ⟨(hθ.sub hq).congr (fun t ht => (he t (Set.uIoc_subset_uIcc ht)).symm), ?_⟩
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_sub hθ hq]

private theorem primitive_integral {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    (∫ t in u..v, 1/log t - 1/(log t)^2) = v/log v - u/log u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht' := hu.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl := Real.log_pos ht'
    apply (((hasDerivAt_id t).fun_div (Real.hasDerivAt_log ht0) hl.ne')).congr_deriv
    dsimp
    field_simp
  · exact (invLog_integrable hu huv).sub (invLogSq_integrable hu huv)

private theorem interval_identity {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b.primeCounting:ℝ) - a.primeCounting =
      (∫ t in (a:ℝ)..b, 1/log t) +
      ((Chebyshev.theta b - b)/log b - (Chebyshev.theta a - a)/log a) + ∫ t in (a:ℝ)..b, ((Chebyshev.theta t - t) / (t * (log t)^2)) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb' := ha'.trans hab'
  have hA := Chebyshev.primeCounting_eq_theta_div_log_add_integral ha'
  have hB := Chebyshev.primeCounting_eq_theta_div_log_add_integral hb'
  rw [Nat.floor_natCast] at hA hB
  have hS := intervalIntegral.integral_add_adjacent_intervals
      (theta_integrable (u := 2) (v := a) le_rfl ha') (theta_integrable ha' hab')
  have hP := primitive_integral (by linarith : (1:ℝ) < a) hab'
  rw [intervalIntegral.integral_sub (invLog_integrable (by linarith) hab')
      (invLogSq_integrable (by linarith) hab')] at hP
  have hE := (error_integral ha' hab').2
  rw [sub_div (Chebyshev.theta (b : ℝ)) (b : ℝ) (log b),
    sub_div (Chebyshev.theta (a : ℝ)) (a : ℝ) (log a)]
  linarith only [hA,hB,hP,hS,hE]

/-- An error bound with a shared lower logarithm L on both endpoints. -/
theorem countInterval_error (H : ThetaEstimate) {a b : ℕ}
    (ha : 4000000 ≤ a) (hab : a ≤ b) {L : ℝ} (hL : 0 < L) (hl : L ≤ log a)
    {C : ℝ} (hC : 0 < C) (hCL : 0.2 ≤ C*L) :
    let central := ∫ t in (a:ℝ)..b, 1/log t
    let radius := C*((a:ℝ)+b)/L^2 + C*((b:ℝ)-a)/L^3
    central-radius ≤ (b.primeCounting:ℝ) - a.primeCounting ∧
      (b.primeCounting:ℝ) - a.primeCounting ≤ central+radius := by
  have ha' : (4000000:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hll {t : ℝ} (ht : (a:ℝ) ≤ t) : L ≤ log t :=
    hl.trans (Real.log_le_log (by linarith) ht)
  have he {t : ℝ} (ht : (a:ℝ) ≤ t) : |(Chebyshev.theta t - t)| ≤ C*t/log t := by
    have hp := hL.trans_le (hll ht)
    refine (H t (ha'.trans ht)).trans ?_
    have hct := mul_le_mul_of_nonneg_right
      (hCL.trans (mul_le_mul_of_nonneg_left (hll ht) hC.le)) (show (0:ℝ) ≤ t by linarith)
    field_simp
    linarith only [hct]
  have hend {t : ℝ} (ht : (a:ℝ) ≤ t) : |(Chebyshev.theta t - t)/log t| ≤ C*t/L^2 := by
    have hp := hL.trans_le (hll ht)
    rw [abs_div, abs_of_pos hp]
    calc
      _ ≤ (C*t/log t)/log t := div_le_div_of_nonneg_right (he ht) hp.le
      _ = C*t/(log t)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hC.le (by linarith [ha'.trans ht])) (by positivity)
        (pow_le_pow_left₀ hL.le (hll ht) _)
  have hdensity {t : ℝ} (ht : (a:ℝ) ≤ t) : |((Chebyshev.theta t - t) / (t * (log t)^2))| ≤ C/L^3 := by
    have ht0 : 0 < t := by linarith
    have hp := hL.trans_le (hll ht)
    rw [abs_div, abs_of_pos (show 0 < t*(log t)^2 by positivity)]
    calc
      _ ≤ (C*t/log t)/(t*(log t)^2) := div_le_div_of_nonneg_right (he ht) (by positivity)
      _ = C/(log t)^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ hL.le (hll ht) _)
  have hi := (error_integral (by linarith : (2:ℝ) ≤ a) hab').1
  have hc (c : ℝ) : IntervalIntegrable (fun _ => c) volume (a:ℝ) b := intervalIntegrable_const
  have hiU := intervalIntegral.integral_mono_on hab' hi (hc (C/L^3))
    (fun t ht => (abs_le.mp (hdensity ht.1)).2)
  have hiL := intervalIntegral.integral_mono_on hab' (hc (-(C/L^3))) hi
    (fun t ht => (abs_le.mp (hdensity ht.1)).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hiU hiL
  have hEndsA := abs_le.mp (hend (t := a) le_rfl)
  have hEndsB := abs_le.mp (hend (t := b) hab')
  have h := interval_identity (by omega : 2 ≤ a) hab
  obtain ⟨hAL,hAU⟩ := hEndsA
  obtain ⟨hBL,hBU⟩ := hEndsB
  constructor <;> ring_nf at h hiU hiL hAL hAU hBL hBU ⊢ <;>
    linarith only [h,hiU,hiL,hAL,hAU,hBL,hBU]

/-- The gap between the main terms. Since x ≤ 3y, the ratio
(t + y) / t is at least 5/4 over the whole interval. -/
theorem difference_integrals {x y U : ℝ} (hx : 1 < x) (hy : 0 < y)
    (hxy : x ≤ 3*y) (hu : log (x+y+y) ≤ U) :
    (0.22:ℝ) * y / U^2 ≤
      (∫ t in x..x+y, 1/log t) - ∫ t in x+y..x+y+y, 1/log t := by
  have hx0 : 0 < x := by linarith
  have hnum : (0.22:ℝ) ≤ log (5/4) := by
    rw [Real.log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
  have hcond (t : ℝ) (ht : t ∈ Set.Icc x (x+y)) :
      (0.22:ℝ) / U^2 ≤ 1/log t - 1/log (t+y) := by
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hty0 : 0 < t+y := by positivity
    have L₁ := Real.log_pos (hx.trans_le ht.1)
    have L₂ := Real.log_pos (by linarith [ht.1] : 1 < t+y)
    have hu₂ : log (t+y) ≤ U :=
      (Real.log_le_log hty0 (show t+y ≤ x+y+y by linarith [ht.2])).trans hu
    have hu₁ : log t ≤ U := (Real.log_le_log ht0 (by linarith)).trans hu₂
    have hd : (0.22:ℝ) ≤ log (t+y)-log t := by
      have hrat : (5:ℝ)/4 ≤ (t+y)/t := (le_div_iff₀ ht0).mpr (by linarith [ht.2])
      rw [← Real.log_div hty0.ne' ht0.ne']
      exact hnum.trans (Real.log_le_log (by norm_num) hrat)
    calc
      _ ≤ (0.22:ℝ)/(log t*log (t+y)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        simpa [pow_two] using mul_le_mul hu₁ hu₂ L₂.le (L₁.le.trans hu₁)
      _ ≤ (log (t+y)-log t)/(log t*log (t+y)) := div_le_div_of_nonneg_right hd (by positivity)
      _ = _ := by field_simp [L₁.ne', L₂.ne']
  have hleft := invLog_integrable hx (show x ≤ x+y by linarith)
  have hright : IntervalIntegrable (fun t : ℝ => 1/log (t+y)) volume x (x+y) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ x+y)] at ht
    have h : 1 < t+y := by linarith [ht.1]
    have hs : ContinuousAt (fun u : ℝ => u+y) t := continuousAt_id.add continuousAt_const
    have hl : ContinuousAt (fun u : ℝ => log (u+y)) t :=
      (Real.continuousAt_log (x := t+y) (by linarith)).comp' (f := fun u : ℝ => u+y) (x := t) hs
    exact ContinuousAt.continuousWithinAt (continuousAt_const.div hl (Real.log_pos h).ne')
  have hInt := intervalIntegral.integral_mono_on (by linarith : x ≤ x+y)
    (intervalIntegrable_const (c := (0.22:ℝ)/U^2)) (hleft.sub hright) hcond
  have hchange := intervalIntegral.integral_comp_add_right (a := x) (b := x+y)
    (f := fun t : ℝ => 1/log t) y
  rw [intervalIntegral.integral_sub hleft hright, hchange,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hInt
  rw [show (0.22:ℝ)*y/U^2 = y*(0.22/U^2) by ring]
  exact hInt

set_option maxHeartbeats 600000 in
private theorem sufficient (H : ThetaEstimate) {x y : ℕ} (hx : 4000000 ≤ x)
    (hy : 0 < y) (hxy : x ≤ 3*y) {L C U : ℝ} (hL : 0 < L)
    (hl : L ≤ log x) (hC : 0 < C) (hCL : 0.2 ≤ C*L) (hu : log ((x:ℝ)+y+y) ≤ U)
    (hSlack : C*(4*(x:ℝ)+4*y)/L^2 + C*(2*y)/L^3 ≤ 0.22*y/U^2) :
    (x+y+y).primeCounting - (x+y).primeCounting ≤ (x+y).primeCounting - x.primeCounting := by
  have hxR : (4000000 : ℝ) ≤ x := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hxyR : (x:ℝ) ≤ 3*y := by exact_mod_cast hxy
  have hleft := (countInterval_error H hx (by omega : x ≤ x+y) hL hl hC hCL).1
  have h2 : L ≤ log ((x+y : ℕ):ℝ) := hl.trans (Real.log_le_log
    (by linarith) (by exact_mod_cast (show x ≤ x+y by omega)))
  have hright := (countInterval_error H (by omega : 4000000 ≤ x+y)
    (by omega : x+y ≤ x+y+y) hL h2 hC hCL).2
  have hmain := difference_integrals (by linarith : 1 < (x:ℝ)) hyR hxyR hu
  push_cast at hleft hright
  have hr : ((x+y+y).primeCounting:ℝ) + x.primeCounting ≤ 2*((x+y).primeCounting:ℝ) := by
    ring_nf at hleft hright hmain hSlack ⊢
    linarith only [hleft,hright,hmain,hSlack]
  have hn : (x+y+y).primeCounting + x.primeCounting ≤ 2*(x+y).primeCounting := by
    exact_mod_cast hr
  omega

/-- Rational comparison used for both ranges of the starting point. -/
private theorem slack {x y L c r m : ℝ} (hy : 0 < y)
    (hL : 0 < L) (hc : 0 < c) (hr : 0 < r)
    (hm : 4*x+4*y ≤ m*y) (hm' : c*m*L + c*2 ≤ 0.22/r^2*L) :
    c*(4*x+4*y)/L^2 + c*(2*y)/L^3 ≤ 0.22*y/(r*L)^2 := by
  calc
    _ ≤ c*(m*y)/L^2 + c*(2*y)/L^3 := by gcongr
    _ = y * (c*m*L + c*2) / L^3 := by
      field_simp
    _ ≤ y * (0.22/r^2*L) / L^3 := by gcongr
    _ = _ := by field_simp

/-- No strict reversal beyond the common cutoff, assuming the published
bound. This works throughout k ≤ x ≤ 3k. -/
theorem no_reversal (H : ThetaEstimate) {x k : ℕ} (hk : 4000000 ≤ k)
    (hkx : k ≤ x) (hxk : x ≤ 3*k) :
    (x+k+k).primeCounting - (x+k).primeCounting ≤ (x+k).primeCounting - x.primeCounting := by
  have hx : 4000000 ≤ x := hk.trans hkx
  have hxR : (4000000:ℝ) ≤ x := by exact_mod_cast hx
  have hkR : (4000000:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hx0 : (0:ℝ) < x := by linarith
  have hkxR : (k:ℝ) ≤ x := by exact_mod_cast hkx
  by_cases h : 2*x ≤ 5*k
  · have h' : (2:ℝ)*x ≤ 5*k := by exact_mod_cast h
    have hL : 15 ≤ log (x:ℝ) := by
      have hh := Real.log_le_log (show (0:ℝ) < 2^8*5^6 by positivity)
        (show (2:ℝ)^8*5^6 ≤ x by linarith)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
      norm_num at hh
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hu : log ((x:ℝ)+k+k) ≤ 1.074 * log x := by
      have hh := Real.log_le_log (by positivity : (0:ℝ) < x+k+k)
        (show (x:ℝ)+k+k ≤ 3*x by linarith)
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hx0.ne'] at hh
      linarith [Real.log_three_lt_d9]
    refine sufficient H hx (by omega) hxk (by linarith) le_rfl
      (C := 1/75) (by norm_num) (by linarith) hu ?_
    exact slack (m := 14) h0 (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
  · have h' : (5:ℝ)*k < 2*x := by exact_mod_cast (lt_of_not_ge h)
    have h'' : (x:ℝ) ≤ 3*k := by exact_mod_cast hxk
    have hL : 16 ≤ log (x:ℝ) := by
      have hh := Real.log_le_log (show (0:ℝ) < 10^7 by positivity)
        (show (10:ℝ)^7 ≤ x by linarith)
      rw [Real.log_pow, show (10:ℝ) = 2*5 by norm_num,
        Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)] at hh
      norm_num at hh
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hu : log ((x:ℝ)+k+k) ≤ 1.037 * log x := by
      have hh := Real.log_le_log (by positivity : (0:ℝ) < x+k+k)
        (show (x:ℝ)+k+k ≤ (3^2/5)*x by linarith)
      rw [Real.log_mul (by norm_num : (3:ℝ)^2/5 ≠ 0) hx0.ne',
        Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hh
      norm_num at hh
      linarith [Real.log_three_lt_d9, Real.log_five_gt_d9]
    refine sufficient H hx (by omega) hxk (by linarith) le_rfl
      (C := 1/80) (by norm_num) (by linarith) hu ?_
    exact slack (m := 16) h0 (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith)

/-- A strict reversal compares the counts in two consecutive length-k intervals. -/
def reversal (d k : ℕ) : Prop :=
  (d*k+k).primeCounting - (d*k).primeCounting <
  (d*k+k+k).primeCounting - (d*k+k).primeCounting

instance (d k : ℕ) : Decidable (reversal d k) := by
  unfold reversal
  infer_instance

/-- Under the cited estimate, the finite test is exhaustive in all three problems. -/
theorem classification (H : ThetaEstimate) {d : ℕ} (h1 : 1 ≤ d) (h3 : d ≤ 3) :
    {k : ℕ | 0 < k ∧ reversal d k} =
      ↑((Finset.Ico 1 4000000).filter (reversal d)) := by
  ext k
  simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨pos, h⟩
    refine ⟨⟨pos, ?_⟩, h⟩
    by_contra! hlarge
    have lo : k ≤ d*k := by simpa using Nat.mul_le_mul_right k h1
    exact (not_lt_of_ge (no_reversal H hlarge lo (Nat.mul_le_mul_right k h3))) h
  · exact fun h => ⟨h.1.1, h.2⟩

end AdjacentPrimeCounts

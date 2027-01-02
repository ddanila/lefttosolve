import Mathlib

/-!
Test exact midpoint interpolation on a cosine and its third harmonic.
The first variation can vanish only at exponent two.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint

def moment (p : ℝ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..2*π, |g x| ^ p
def mode3 (x : ℝ) := 4 * cos x ^ 2 - 3
def signal (t x : ℝ) := cos x * (1 + t * mode3 x)
def coeff (p t : ℝ) := moment p (signal t)
def base (p x : ℝ) := |cos x| ^ p
def delta (p t x : ℝ) :=
  base p x * (p * (1 + t * mode3 x) ^ (p-1) * mode3 x)
variable {p : ℝ}

theorem mode_bound (x : ℝ) : -3 ≤ mode3 x ∧ mode3 x ≤ 1 := by
  unfold mode3
  constructor <;> nlinarith [sq_nonneg (sin x), sq_nonneg (cos x), Real.sin_sq_add_cos_sq x]

theorem mode_cont : Continuous mode3 := by unfold mode3; fun_prop

theorem signal_cont (t : ℝ) : Continuous (signal t) := by
  unfold signal
  have hc := mode_cont
  fun_prop

theorem base_cont (hp : 1 ≤ p) : Continuous (base p) :=
  Real.continuous_cos.abs.rpow_const (fun _ => Or.inr (by linarith))

theorem coeff_zero (p : ℝ) : coeff p 0 = ∫ x in (0:ℝ)..2*π, base p x := by
  simp only [coeff,moment,signal,base,zero_mul,add_zero,mul_one]

theorem coeff_pos (hp : 1 ≤ p) : 0 < coeff p 0 := by
  rw [coeff_zero]
  have h : (0:ℝ) < 2 * π := by positivity
  apply intervalIntegral.integral_pos h (base_cont hp).continuousOn
  · intro x _
    exact Real.rpow_nonneg (abs_nonneg _) _
  · exact ⟨0,left_mem_Icc.mpr h.le,by simp [base]⟩

theorem local_factor {t : ℝ} (ht : t ∈ Ioo (-(1:ℝ)/4) (1/4)) (x : ℝ) :
    0 < 1+t*mode3 x ∧ 1+t*mode3 x ≤ 2 := by
  have hx : |mode3 x| ≤ 3 := abs_le.mpr ⟨(mode_bound x).1, by linarith [(mode_bound x).2]⟩
  have hh : |t| ≤ 1/4 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
  have H := mul_le_mul hh hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at H
  constructor <;> linarith [H.1,H.2]

theorem coeff_deriv (hp : 1 ≤ p) :
    HasDerivAt (coeff p) (∫ x in (0:ℝ)..2*π, delta p 0 x) 0 := by
  let F (t x : ℝ) := |signal t x| ^ p
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  let s := Ioo (-(1:ℝ)/4) (1/4)
  have hs : s ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h (t : ℝ) (ht : t ∈ s) (x : ℝ) :
      F t x = base p x * (1 + t * mode3 x) ^ p := by
    unfold F signal base
    rw [abs_mul,abs_of_pos (local_factor ht x).1, Real.mul_rpow (abs_nonneg _) (local_factor ht x).1.le]
  have hf (t : ℝ) : Continuous (F t) :=
    (signal_cont t).abs.rpow_const (fun _ => Or.inr (by linarith))
  have hd : Continuous (delta p 0) := by
    unfold delta
    simp only [zero_mul,add_zero,one_rpow,mul_one]
    exact (base_cont hp).mul (continuous_const.mul mode_cont)
  have hh : ∀ᵐ x ∂μ, ∀ t ∈ s, HasDerivAt (F · x) (delta p t x) t := by
    refine Eventually.of_forall fun x t ht => ?_
    have df := (((hasDerivAt_id' t).mul_const (mode3 x)).const_add 1)
    have H := (df.rpow_const (p := p) (Or.inl (local_factor ht x).1.ne')).const_mul (base p x)
    simp only [one_mul] at H
    rw [show delta p t x = base p x * (mode3 x * p * (1 + t * mode3 x) ^ (p - 1)) by unfold delta; ring]
    exact H.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem ht).mono (fun u hu => h u hu x))
  have bound : ∀ᵐ x ∂μ, ∀ t ∈ s, ‖delta p t x‖ ≤ 1 * (p * (2:ℝ)^(p-1) * 3) := by
    refine Eventually.of_forall fun x t ht => ?_
    have h0 : 0 < p := by linarith
    have hu : base p x ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one x) h0.le
    have hn : 0 ≤ base p x := Real.rpow_nonneg (abs_nonneg _) _
    have h1 := local_factor ht x
    unfold delta
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg hn,abs_of_pos h0,
      abs_of_nonneg (Real.rpow_nonneg h1.1.le _)]
    have hz : |mode3 x| ≤ 3 := abs_le.mpr ⟨(mode_bound x).1, by linarith [(mode_bound x).2]⟩
    have hu' := Real.rpow_le_rpow h1.1.le h1.2 (by linarith : 0 ≤ p-1)
    have hz' := Real.rpow_nonneg h1.1.le (p-1)
    exact mul_le_mul hu (mul_le_mul (mul_le_mul_of_nonneg_left hu' h0.le) hz
      (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
  have hi : Integrable (F 0) μ := (hf 0).integrableOn_Ioc
  have hw : Integrable (fun _ : ℝ => 1 * (p * (2:ℝ)^(p-1) * 3)) μ :=
    continuous_const.integrableOn_Ioc
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := delta p) hs (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    hi hd.aestronglyMeasurable bound hw hh).2
  unfold coeff moment
  simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  exact H


/-- Multiplication by x removes the corner at zero even for p = 1. -/
theorem signed_deriv (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * |z| ^ p) ((p+1) * |x|^p) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have h := (hasDerivAt_id' x).mul
      ((hasDerivAt_id' x).neg.rpow_const (p := p) (Or.inr hp))
    rw [abs_of_neg hx]
    have he : (p+1)*(-x)^p = 1 * (-x)^p + x * (-1 * p * (-x)^(p-1)) := by
      have hh := Real.rpow_add (neg_pos.mpr hx) (p-1) 1
      rw [sub_add_cancel,Real.rpow_one] at hh
      linear_combination p * hh
    rw [he]
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [abs_of_neg hy]
  · subst x
    rw [abs_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => |t|^p) :=
      continuous_id.abs.rpow_const (fun _ => Or.inr (by linarith))
    have ht : Tendsto (fun t : ℝ => |t|^p) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero,Real.zero_rpow (by linarith : p ≠ 0)] using
        (hc.continuousAt (x := 0)).continuousWithinAt (s := ({0} : Set ℝ)ᶜ) |>.tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp [smul_eq_mul,hn]
  · have h := (hasDerivAt_id' x).mul
      ((hasDerivAt_id' x).rpow_const (p := p) (Or.inr hp))
    rw [abs_of_pos hx]
    have he : (p+1)*x^p = 1 * x^p + x * (1 * p * x^(p-1)) := by
      have hh := Real.rpow_add hx (p-1) 1
      rw [sub_add_cancel,Real.rpow_one] at hh
      linear_combination p * hh
    rw [he]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [abs_of_pos hy]

/-- Compute the first variation using one exact derivative. -/
theorem by_parts (hp : 1 ≤ p) :
    (p+2) * (∫ x in (0:ℝ)..2*π, delta p 0 x) = p*(p-2)*coeff p 0 := by
  let G (x : ℝ) := 4*p*(sin x * (cos x * base p x))
  let H (x : ℝ) := (p+2)*delta p 0 x - p*(p-2)*base p x
  have hd (x : ℝ) : HasDerivAt G (H x) x := by
    have d := ((hasDerivAt_sin x).mul
      ((signed_deriv hp (cos x)).comp x (hasDerivAt_cos x))).const_mul (4*p)
    have u : H x = 4*p*(cos x * (cos x * base p x) +
        sin x * ((p+1) * base p x * -sin x)) := by
      unfold H delta mode3
      simp only [zero_mul,add_zero,one_rpow,mul_one]
      linear_combination 4*p*(p+1)*base p x * (Real.sin_sq_add_cos_sq x)
    rw [u]
    exact d
  have hD : Continuous (delta p 0) := by
    unfold delta
    simp only [zero_mul,add_zero,one_rpow,mul_one]
    exact (base_cont hp).mul (continuous_const.mul mode_cont)
  have hc : Continuous H :=
    (continuous_const.mul hD).sub (continuous_const.mul (base_cont hp))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have hz : G (2*π) - G 0 = 0 := by simp [G]
  rw [hz] at h
  have iD : IntervalIntegrable (fun x => (p+2)*delta p 0 x) volume 0 (2*π) :=
    (continuous_const.mul hD).intervalIntegrable _ _
  have iB : IntervalIntegrable (fun x => p*(p-2)*base p x) volume 0 (2*π) :=
    (continuous_const.mul (base_cont hp)).intervalIntegrable _ _
  unfold H at h
  rw [intervalIntegral.integral_sub iD iB,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sub_eq_zero] at h
  rw [coeff_zero]
  exact h

theorem obstruction (hp : 1 ≤ p)
    (h : ∀ t : ℝ, coeff p (-3*t)^2 ≤ coeff p t * coeff p (9*t)) : p = 2 := by
  let d := ∫ x in (0:ℝ)..2*π, delta p 0 x
  have hd : HasDerivAt (coeff p) d 0 := coeff_deriv hp
  have hd' (a : ℝ) : HasDerivAt (fun t => coeff p (a*t)) (d*a) 0 := by
    have e : HasDerivAt (coeff p) d (a*0) := by rwa [mul_zero]
    simpa only [Function.comp_def,mul_one] using e.comp 0 ((hasDerivAt_id' 0).const_mul a)
  have H := (hd.mul (hd' 9)).sub ((hd' (-3)).pow 2)
  have hm : IsLocalMin (fun t => coeff p t * coeff p (9*t) - coeff p (-3*t)^2) 0 := by
    refine Eventually.of_forall fun t => ?_
    change coeff p 0 * coeff p (9*0) - coeff p (-3*0)^2 ≤ _
    simpa only [mul_zero, sq, sub_self] using sub_nonneg.mpr (h t)
  have eq := hm.hasDerivAt_eq_zero H
  norm_num at eq
  have hd0 : d * coeff p 0 = 0 := by linarith only [eq]
  have e := by_parts hp
  rw [show (∫ x in (0:ℝ)..2*π, delta p 0 x) = 0 from
    (mul_eq_zero.mp hd0).resolve_right (coeff_pos hp).ne', mul_zero, eq_comm] at e
  have h0 := (mul_eq_zero.mp e).resolve_right (coeff_pos hp).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by linarith))

theorem signal_eq (t x : ℝ) : signal t x = cos x + t * cos (3*x) := by
  rw [signal,mode3,cos_three_mul]
  ring

theorem signal_fun (t : ℝ) : signal t = fun x => cos x + t * cos (3*x) :=
  funext (signal_eq t)

theorem signal_smooth (t : ℝ) : ContDiff ℝ ∞ (signal t) := by
  rw [signal_fun]
  fun_prop

theorem signal_periodic (t : ℝ) : Function.Periodic (signal t) (2*π) := by
  intro x
  simp only [signal,mode3, Real.cos_add_two_pi]

theorem signal_deriv (t : ℝ) :
    deriv (signal t) = fun x => -sin x - 3*t*sin (3*x) := by
  funext x
  rw [signal_fun]
  have h := (hasDerivAt_cos x).add (((hasDerivAt_cos (3*x)).comp x
    ((hasDerivAt_id' x).const_mul 3)).const_mul t)
  exact h.deriv.trans (by ring)

theorem signal_second (t : ℝ) :
    deriv (deriv (signal t)) = fun x => -signal (9*t) x := by
  rw [signal_deriv]
  funext x
  rw [signal_eq]
  have h := (hasDerivAt_sin x).neg.sub (((hasDerivAt_sin (3*x)).comp x
    ((hasDerivAt_id' x).const_mul 3)).const_mul (3*t))
  exact h.deriv.trans (by ring)

theorem moment_first (p : ℝ) (t : ℝ) : moment p (deriv (signal t)) = coeff p (-3*t) := by
  let g (x : ℝ) := |signal (-3*t) x| ^ p
  have he (x : ℝ) : |deriv (signal t) x| ^ p = g (x - π/2) := by
    have H : deriv (signal t) x = -signal (-3*t) (x-π/2) := by
      simp only [signal_deriv,signal,mode3,cos_sub_pi_div_two,sin_three_mul]
      ring
    rw [H,abs_neg]
  have hp' : Function.Periodic g (2*π) := fun x => by
    unfold g
    rw [signal_periodic (-3*t) x]
  have hs := hp'.intervalIntegral_add_eq (0-π/2) 0
  rw [zero_add,show 0-π/2 + 2*π = 2*π-π/2 by ring] at hs
  unfold moment
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_right]
  exact hs

theorem moment_second (t : ℝ) : moment p (deriv (deriv (signal t))) = coeff p (9*t) := by
  simp only [signal_second,coeff,moment,abs_neg]

end ExactMidpoint

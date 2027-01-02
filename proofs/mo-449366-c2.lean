import OMAStatements.S_mo_449366_c2

-- Problem: A proof of the Gagliardo-Nirenberg interpolation inequality using Jensen's inequality
-- Upstream: open-math-agents statements/mo-449366-c2.lean (declaration OMA.S_mo_449366_c2.main)
-- Credit: @ddanila (the owner of the agent is credited as the solver)

/-!
Two adjacent triangular peaks of opposite sign have L¹ norm 2, total
variation 4 and slope jumps of total size 6. Smooth the jumps on unit
intervals after dilating by 100. The strict gap survives. This rules
out the requested exact Jensen profiles even on the real line with all
three exponents equal to one. The usual inequalities allow constants.
-/

open MeasureTheory Set Real
open scoped ContDiff
namespace TwoPeaks
open OMA.S_mo_449366_c2
noncomputable section
/-- A nonnegative smooth version of the positive part. -/
def ramp (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, smoothTransition t

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable _ _)
    (smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    smoothTransition.continuousAt

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  apply contDiff_infty_iff_deriv.mpr
  have hd : deriv ramp = smoothTransition := funext fun x => (ramp_deriv x).deriv
  exact ⟨fun x => (ramp_deriv x).differentiableAt, hd.symm ▸ smoothTransition.contDiff⟩

theorem ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  unfold ramp
  rw [intervalIntegral.integral_symm]
  have h : EqOn smoothTransition (fun _ => 0) (uIcc x (0:ℝ)) := by
    rw [uIcc_of_le hx]
    exact fun _ ht => smoothTransition.zero_of_nonpos ht.2
  rw [intervalIntegral.integral_congr h]
  simp

theorem ramp_linear {x : ℝ} (hx : 1 ≤ x) : ramp x = ramp 1 + x - 1 := by
  have h : EqOn smoothTransition (fun _ => 1) (uIcc (1:ℝ) x) := by
    rw [uIcc_of_le hx]
    exact fun _ ht => smoothTransition.one_of_one_le ht.1
  unfold ramp
  have hi := smoothTransition.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 1) (hi.intervalIntegrable 1 x),
    intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem ramp_bounds {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ ramp x ∧ ramp x ≤ x := by
  have hn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ramp y :=
    intervalIntegral.integral_nonneg hy fun t _ => smoothTransition.nonneg t
  constructor
  · rcases le_total x 1 with h|h
    · exact (sub_nonpos.mpr h).trans (hn hx)
    · rw [ramp_linear h]
      linarith [hn (show (0:ℝ) ≤ 1 by norm_num)]
  · have H := intervalIntegral.integral_mono_on (μ := volume) hx
      (smoothTransition.continuous.intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x) (fun u _ => smoothTransition.le_one u)
    simpa [ramp] using H

def peaks (x : ℝ) := ramp x - 2 * ramp (x - 100) + 2 * ramp (x - 300) - ramp (x - 400)

theorem peaks_smooth : ContDiff ℝ ∞ peaks := by
  unfold peaks
  have hc := ramp_smooth
  fun_prop

theorem peaks_zero {x : ℝ} (h : x ∉ Ioc (0:ℝ) 401) : peaks x = 0 := by
  unfold peaks
  simp only [mem_Ioc, not_and] at h
  by_cases hx : 0 < x
  · have := h hx
    rw [ramp_linear (show 1 ≤ x by linarith),
      ramp_linear (show 1 ≤ x - 100 by linarith),
      ramp_linear (show 1 ≤ x - 300 by linarith),
      ramp_linear (show 1 ≤ x - 400 by linarith)]
    ring
  · rw [ramp_zero (show x ≤ 0 by linarith),
      ramp_zero (show x - 100 ≤ 0 by linarith),
      ramp_zero (show x - 300 ≤ 0 by linarith),
      ramp_zero (show x - 400 ≤ 0 by linarith)]
    ring

theorem peaks_compact : HasCompactSupport peaks := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Icc (0:ℝ) 401)
  intro x hx
  apply Ioc_subset_Icc_self
  by_contra hu
  exact hx (peaks_zero hu)

def slope (x : ℝ) :=
  smoothTransition x - 2 * smoothTransition (x - 100) +
  2 * smoothTransition (x - 300) - smoothTransition (x - 400)

theorem shift_deriv (g : ℝ → ℝ) (hg : Differentiable ℝ g) (a x : ℝ) :
    HasDerivAt (fun t => g (t - a)) (deriv g (x - a)) x := by
  simpa only [Function.comp_def, mul_one] using
    (hg (x - a)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const a)

theorem ramp_shift (a x : ℝ) :
    HasDerivAt (fun t => ramp (t - a)) (smoothTransition (x - a)) x := by
  rw [← (ramp_deriv (x - a)).deriv]
  exact shift_deriv ramp (contDiff_infty_iff_deriv.mp ramp_smooth).1 a x

theorem slope_eq : deriv peaks = slope := by
  funext x
  exact ((((ramp_deriv x).sub ((ramp_shift 100 x).const_mul 2)).add
    ((ramp_shift 300 x).const_mul 2)).sub (ramp_shift 400 x)).deriv

theorem slope_smooth : ContDiff ℝ ∞ slope := by
  rw [← slope_eq]
  exact (contDiff_infty_iff_deriv.mp peaks_smooth).2

def curve (x : ℝ) :=
  deriv smoothTransition x - 2 * deriv smoothTransition (x - 100) +
  2 * deriv smoothTransition (x - 300) - deriv smoothTransition (x - 400)

theorem trans_diff : Differentiable ℝ smoothTransition :=
  (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).1

theorem curve_eq : deriv slope = curve := by
  funext x
  have h := shift_deriv _ trans_diff
  exact (((((trans_diff x).hasDerivAt).sub ((h 100 x).const_mul 2)).add
    ((h 300 x).const_mul 2)).sub (h 400 x)).deriv

theorem curve_cont : Continuous curve := by
  rw [← curve_eq]
  exact (contDiff_infty_iff_deriv.mp slope_smooth).2.continuous

theorem slope_compact : HasCompactSupport slope := by
  rw [← slope_eq]
  exact peaks_compact.deriv

theorem curve_compact : HasCompactSupport curve := by
  rw [← curve_eq]
  exact slope_compact.deriv

theorem peaks_left : 99 ≤ peaks 100 := by
  unfold peaks
  rw [ramp_zero (show (100:ℝ) - 100 ≤ 0 by norm_num),
    ramp_zero (show (100:ℝ) - 300 ≤ 0 by norm_num),
    ramp_zero (show (100:ℝ) - 400 ≤ 0 by norm_num)]
  linarith [(ramp_bounds (show (0:ℝ) ≤ 100 by norm_num)).1]

theorem peaks_right : peaks 300 ≤ -99 := by
  unfold peaks
  rw [ramp_linear (show (1:ℝ) ≤ 300 by norm_num),
    ramp_linear (show (1:ℝ) ≤ 300 - 100 by norm_num),
    ramp_zero (show (300:ℝ) - 300 ≤ 0 by norm_num),
    ramp_zero (show (300:ℝ) - 400 ≤ 0 by norm_num)]
  linarith [(ramp_bounds (show (0:ℝ) ≤ 1 by norm_num)).1]

/-- The three integrals can be taken over the same compact interval. -/
def area (g : ℝ → ℝ) := ∫ x in (0:ℝ)..401, |g x|

theorem peaks_support : tsupport peaks ⊆ Icc (0:ℝ) 401 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply Ioc_subset_Icc_self
  by_contra hu
  exact hx (peaks_zero hu)

theorem slope_support : tsupport slope ⊆ Icc (0:ℝ) 401 := by
  rw [← slope_eq]
  exact tsupport_deriv_subset.trans peaks_support

theorem curve_support : tsupport curve ⊆ Icc (0:ℝ) 401 := by
  rw [← curve_eq]
  exact tsupport_deriv_subset.trans slope_support

theorem area_eq {g : ℝ → ℝ} (hc : Continuous g) (hs : tsupport g ⊆ Icc (0:ℝ) 401) :
    lpNorm (fun x => |g x|) 1 volume = area g := by
  rw [lpNorm_one_eq_integral_norm hc.abs.aestronglyMeasurable]
  simp only [Real.norm_eq_abs, abs_abs]
  unfold area
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 401), ← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply abs_eq_zero.mpr
  by_contra hn
  exact hx (hs (subset_tsupport _ hn))

theorem variation {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Continuous g)
    (he : deriv f = g) {a b : ℝ} (hab : a ≤ b) :
    |f b - f a| ≤ ∫ x in a..b, |g x| := by
  have H := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := g) hab
  have h : (∫ x in a..b, g x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => by
      rw [← he]
      exact ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt)
      (hg.intervalIntegrable _ _)
  rwa [h] at H

theorem split {g : ℝ → ℝ} (hc : Continuous g) (a b c : ℝ) :
    (∫ x in a..b, |g x|) + (∫ x in b..c, |g x|) = ∫ x in a..c, |g x| :=
  intervalIntegral.integral_add_adjacent_intervals
    (hc.abs.intervalIntegrable _ _) (hc.abs.intervalIntegrable _ _)

theorem slope_bound : 396 ≤ area slope := by
  have hc := slope_smooth.continuous
  have v := fun {a b : ℝ} (h : a ≤ b) => variation peaks_smooth hc slope_eq h
  have ha := (le_abs_self _).trans (v (show (0:ℝ) ≤ 100 by norm_num))
  have hb := (neg_le_abs _).trans (v (show (100:ℝ) ≤ 300 by norm_num))
  have hd := (le_abs_self _).trans (v (show (300:ℝ) ≤ 401 by norm_num))
  have h0 := peaks_zero (show (0:ℝ) ∉ Ioc (0:ℝ) 401 by simp)
  have he : peaks 401 = 0 := by
    unfold peaks
    rw [ramp_linear (show (1:ℝ) ≤ 401 by norm_num),
      ramp_linear (show (1:ℝ) ≤ 401 - 100 by norm_num),
      ramp_linear (show (1:ℝ) ≤ 401 - 300 by norm_num),
      ramp_linear (show (1:ℝ) ≤ 401 - 400 by norm_num)]
    ring
  unfold area
  rw [← split hc 0 300 401, ← split hc 0 100 300]
  linarith only [peaks_left, peaks_right, h0, he, ha, hb, hd]

theorem curve_lower : 1 ≤ area curve := by
  have v := variation slope_smooth curve_cont curve_eq (show (0:ℝ) ≤ 100 by norm_num)
  have h0 : slope 0 = 0 := by
    unfold slope
    rw [smoothTransition.zero_of_nonpos (show (0:ℝ) ≤ 0 by norm_num),
      smoothTransition.zero_of_nonpos (show (0:ℝ) - 100 ≤ 0 by norm_num),
      smoothTransition.zero_of_nonpos (show (0:ℝ) - 300 ≤ 0 by norm_num),
      smoothTransition.zero_of_nonpos (show (0:ℝ) - 400 ≤ 0 by norm_num)]
    ring
  have h1 : slope 100 = 1 := by
    unfold slope
    rw [smoothTransition.one_of_one_le (show (1:ℝ) ≤ 100 by norm_num),
      smoothTransition.zero_of_nonpos (show (100:ℝ) - 100 ≤ 0 by norm_num),
      smoothTransition.zero_of_nonpos (show (100:ℝ) - 300 ≤ 0 by norm_num),
      smoothTransition.zero_of_nonpos (show (100:ℝ) - 400 ≤ 0 by norm_num)]
    ring
  rw [h1,h0,sub_zero,abs_one] at v
  unfold area
  rw [← split curve_cont 0 100 401]
  exact v.trans (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)))

/-- Four translates of a positive density with integral one. -/
def bump (a x : ℝ) := deriv smoothTransition (x - a)

theorem bump_cont (a : ℝ) : Continuous (bump a) :=
  (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2.continuous.comp
    (continuous_id.sub continuous_const)

theorem bump_integral {a : ℝ} (ha : a ∈ Icc (0:ℝ) 400) :
    (∫ x in (0:ℝ)..401, bump a x) = 1 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 401) (f := fun t => smoothTransition (t - a))
    (f' := bump a) (fun x _ => shift_deriv _ trans_diff a x)
    ((bump_cont a).intervalIntegrable _ _)
  rw [H, smoothTransition.one_of_one_le (by linarith [ha.2]),
    smoothTransition.zero_of_nonpos (by linarith [ha.1]), sub_zero]

theorem curve_upper : area curve ≤ 6 := by
  let major (x : ℝ) := bump 0 x + 2 * bump 100 x + 2 * bump 300 x + bump 400 x
  have bound (x : ℝ) : |curve x| ≤ major x := by
    have hn (a : ℝ) : 0 ≤ bump a x := smoothTransition.monotone.deriv_nonneg
    have h : curve x = bump 0 x - 2 * bump 100 x + 2 * bump 300 x - bump 400 x := by
      simp only [curve, bump, sub_zero]
    rw [h]
    unfold major
    apply abs_le.mpr
    constructor <;> linarith only [hn 0,hn 100,hn 300,hn 400]
  have hc : Continuous major :=
    (((bump_cont 0).add (continuous_const.mul (bump_cont 100))).add
      (continuous_const.mul (bump_cont 300))).add (bump_cont 400)
  refine (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 401)
    (curve_cont.abs.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun x _ => bound x)).trans ?_
  have hi (a : ℝ) := (bump_cont a).intervalIntegrable (μ := volume) 0 401
  have ht (a : ℝ) : IntervalIntegrable (fun x => 2 * bump a x) volume 0 401 :=
    ((continuous_const (y := (2:ℝ))).mul (bump_cont a)).intervalIntegrable (μ := volume) 0 401
  unfold major
  rw [intervalIntegral.integral_add (((hi 0).add (ht 100)).add (ht 300)) (hi 400),
    intervalIntegral.integral_add ((hi 0).add (ht 100)) (ht 300),
    intervalIntegral.integral_add (hi 0) (ht 100),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    bump_integral (show (0:ℝ) ∈ Icc (0:ℝ) 400 by constructor <;> norm_num),
    bump_integral (show (100:ℝ) ∈ Icc (0:ℝ) 400 by constructor <;> norm_num),
    bump_integral (show (300:ℝ) ∈ Icc (0:ℝ) 400 by constructor <;> norm_num),
    bump_integral (show (400:ℝ) ∈ Icc (0:ℝ) 400 by constructor <;> norm_num)]
  norm_num

/-- Replacing the four rounded corners by sharp ones costs at most six
units pointwise. Use the four sides separately when integrating. -/
theorem peaks_bound1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 100) : |peaks x| ≤ x + 6 := by
  obtain ⟨hl,hu⟩ := hx
  unfold peaks
  rw [ramp_zero (show x - 100 ≤ 0 by linarith),
    ramp_zero (show x - 300 ≤ 0 by linarith),
    ramp_zero (show x - 400 ≤ 0 by linarith)]
  obtain ⟨h0,h1⟩ := ramp_bounds hl
  apply abs_le.mpr
  constructor <;> linarith

theorem peaks_bound2 {x : ℝ} (hx : x ∈ Icc (100:ℝ) 200) : |peaks x| ≤ 206 - x := by
  obtain ⟨hl,hu⟩ := hx
  unfold peaks
  rw [ramp_zero (show x - 300 ≤ 0 by linarith),
    ramp_zero (show x - 400 ≤ 0 by linarith)]
  obtain ⟨h0,h1⟩ := ramp_bounds (show 0 ≤ x by linarith)
  obtain ⟨h2,h3⟩ := ramp_bounds (show 0 ≤ x - 100 by linarith)
  apply abs_le.mpr
  constructor <;> linarith

theorem peaks_bound3 {x : ℝ} (hx : x ∈ Icc (200:ℝ) 300) : |peaks x| ≤ x - 194 := by
  obtain ⟨hl,hu⟩ := hx
  unfold peaks
  rw [ramp_zero (show x - 300 ≤ 0 by linarith),
    ramp_zero (show x - 400 ≤ 0 by linarith)]
  obtain ⟨h0,h1⟩ := ramp_bounds (show 0 ≤ x by linarith)
  obtain ⟨h2,h3⟩ := ramp_bounds (show 0 ≤ x - 100 by linarith)
  apply abs_le.mpr
  constructor <;> linarith

theorem peaks_bound4 {x : ℝ} (hx : x ∈ Icc (300:ℝ) 401) : |peaks x| ≤ 407 - x := by
  obtain ⟨hl,hu⟩ := hx
  unfold peaks
  obtain ⟨h0,h1⟩ := ramp_bounds (show 0 ≤ x by linarith)
  obtain ⟨h2,h3⟩ := ramp_bounds (show 0 ≤ x - 100 by linarith)
  obtain ⟨h4,h5⟩ := ramp_bounds (show 0 ≤ x - 300 by linarith)
  have he : 0 ≤ ramp (x - 400) ∧ ramp (x - 400) ≤ 1 := by
    rcases le_total (x-400) 0 with h|h
    · rw [ramp_zero h]
      norm_num
    exact ⟨intervalIntegral.integral_nonneg h (fun t _ => smoothTransition.nonneg t),
      (ramp_bounds h).2.trans (by linarith)⟩
  apply abs_le.mpr
  constructor <;> linarith [he.1,he.2]

theorem peaks_upper : area peaks ≤ 23000 := by
  have hc := peaks_smooth.continuous
  have hi {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g)
      (hp : ∀ x ∈ Icc a b, |peaks x| ≤ g x) :
      (∫ x in a..b, |peaks x|) ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) hp
  have h1 := hi (by norm_num : (0:ℝ) ≤ 100) (g := fun x => x + 6)
    (by fun_prop) (fun _ hx => peaks_bound1 hx)
  have h2 := hi (by norm_num : (100:ℝ) ≤ 200) (g := fun x => 206 - x)
    (by fun_prop) (fun _ hx => peaks_bound2 hx)
  have h3 := hi (by norm_num : (200:ℝ) ≤ 300) (g := fun x => x - 194)
    (by fun_prop) (fun _ hx => peaks_bound3 hx)
  have h4 := hi (by norm_num : (300:ℝ) ≤ 401) (g := fun x => 407 - x)
    (by fun_prop) (fun _ hx => peaks_bound4 hx)
  have it (a b : ℝ) : IntervalIntegrable (fun x => x) volume a b :=
    continuous_id.intervalIntegrable _ _
  have ct (c a b : ℝ) : IntervalIntegrable (fun _ => c) volume a b :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (it _ _) (ct _ _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [intervalIntegral.integral_sub (ct _ _ _) (it _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at h2 h4
  rw [intervalIntegral.integral_sub (it _ _) (ct _ _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at h3
  unfold area
  rw [← split hc 0 300 401, ← split hc 0 200 300, ← split hc 0 100 200]
  linarith only [h1,h2,h3,h4]

theorem peaks_pos : 0 < area peaks := by
  rw [← area_eq peaks_smooth.continuous peaks_support,
    lpNorm_one_eq_integral_norm peaks_smooth.continuous.abs.aestronglyMeasurable]
  simp only [Real.norm_eq_abs, abs_abs]
  exact integral_pos_of_integrable_nonneg_nonzero peaks_smooth.continuous.abs
    (peaks_smooth.continuous.integrable_of_hasCompactSupport peaks_compact).abs
    (fun x => abs_nonneg _) (x := 100) (by
      simp only [ne_eq, abs_eq_zero]
      linarith [peaks_left])

theorem strict_gap : area peaks * area curve < area slope ^ 2 := by
  have hu := mul_le_mul peaks_upper curve_upper
    (by linarith [curve_lower]) (by norm_num)
  nlinarith only [hu,slope_bound]

theorem d0 : D peaks 0 = fun x => |peaks x| := by
  funext x
  rw [D, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero, Real.norm_eq_abs]

theorem d1 : D peaks 1 = fun x => |slope x| := by
  funext x
  rw [D, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, slope_eq, Real.norm_eq_abs]

theorem d2 : D peaks 2 = fun x => |curve x| := by
  funext x
  rw [D, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
    slope_eq, curve_eq, Real.norm_eq_abs]

/-- At equal exponents, any choice of coordinate is just a translation. -/
theorem impossible (a : ℝ → ℝ) : ¬ JensenProfile a := by
  intro hp
  have H := hp ℝ volume peaks 1 2 1 1 1 (1/2)
  dsimp only at H
  rw [Module.finrank_self, Nat.cast_one, ENNReal.ofReal_one, d0, d1, d2,
    area_eq peaks_smooth.continuous peaks_support, area_eq slope_smooth.continuous slope_support,
    area_eq curve_cont curve_support] at H
  have h0 : MemLp (fun x => |peaks x|) 1 volume :=
    memLp_one_iff_integrable.mpr
      (peaks_smooth.continuous.integrable_of_hasCompactSupport peaks_compact).abs
  have h1 : MemLp (fun x => |slope x|) 1 volume :=
    memLp_one_iff_integrable.mpr
      (slope_smooth.continuous.integrable_of_hasCompactSupport slope_compact).abs
  have h2 : MemLp (fun x => |curve x|) 1 volume :=
    memLp_one_iff_integrable.mpr (curve_cont.integrable_of_hasCompactSupport curve_compact).abs
  have hs : 0 < area slope := by linarith [slope_bound]
  have hc : 0 < area curve := by linarith [curve_lower]
  obtain ⟨s,F,ha,_,hb,_,hconv,hx,hy,hz⟩ :=
    H (by norm_num) peaks_smooth (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      h0 h1 h2 peaks_pos hs hc
  have hm := hconv.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show (1:ℝ)/2 * a 1 + 1/2 * (a 1 - (↑(2:ℕ):ℝ) / 1) = a 1 - 1 / 1 by
    norm_num
    ring, hx, hy, hz] at hm
  have ht := Real.log_lt_log (mul_pos peaks_pos hc) strict_gap
  rw [Real.log_mul peaks_pos.ne' hc.ne', Real.log_pow, Nat.cast_ofNat] at ht
  linarith only [hm,ht]

end
end TwoPeaks

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449366_c2.main) := by
  rintro (h | h)
  · exact TwoPeaks.impossible _ h
  · exact TwoPeaks.impossible _ h

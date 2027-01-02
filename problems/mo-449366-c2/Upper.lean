import Mathlib

/-!
Sharp L¹ interpolation on the real line. This is the order-two case
of the classical Kolmogorov–Stein inequality. The proof here uses a
central difference with integral remainder.
-/

open MeasureTheory Set Real
open scoped ContDiff
namespace SharpL1
noncomputable section

def mass (f : ℝ → ℝ) : ℝ := ∫ x, |f x|

theorem mass_nonneg (f : ℝ → ℝ) : 0 ≤ mass f := integral_nonneg fun _ => abs_nonneg _

def cost (g : ℝ → ℝ) (h c x : ℝ) :=
  ∫ t in (0:ℝ)..h, (h - t) * |g (x + c*t)|

theorem cost_integral {g : ℝ → ℝ} (hg : Continuous g) (gi : Integrable g)
    {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    Integrable (cost g h c) ∧ (∫ x, cost g h c x) = h ^ 2 / 2 * mass g := by
  let W (x t : ℝ) := (h - t) * |g (x + c*t)|
  have hw (t : ℝ) : Integrable (fun x => W x t) :=
    ((gi.comp_add_right (c*t)).abs.const_mul (h-t))
  have pos (t : ℝ) (ht : t ∈ Ioc 0 h) (x : ℝ) : 0 ≤ W x t :=
    mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg _)
  have he (t : ℝ) : (∫ x, W x t) = (h-t) * mass g := by
    unfold W
    rw [integral_const_mul, integral_add_right_eq_self (fun x => |g x|) (c*t)]
    rfl
  have hc : Continuous (Function.uncurry W) := by
    unfold Function.uncurry W
    fun_prop
  have hi : Integrable (Function.uncurry W) (volume.prod (volume.restrict (Ioc 0 h))) := by
    apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hw, ?_⟩
    have H : Continuous (fun t => (h - t) * mass g) := by fun_prop
    have H' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp
      (H.intervalIntegrable (μ := volume) 0 h)
    apply Integrable.congr H'
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    dsimp only [Function.uncurry]
    rw [← he]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (pos t ht x)).symm
  have eq : cost g h c = fun x => ∫ t in Ioc 0 h, W x t := by
    funext x
    exact intervalIntegral.integral_of_le hh
  rw [eq]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp only [he]
  rw [← intervalIntegral.integral_of_le hh, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (g := fun x => x) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
      smul_eq_mul]
  ring

theorem difference {f g k : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k)
    {h c : ℝ} (hh : 0 ≤ h) (hc : c^2 = 1) (x : ℝ) :
    |f (x + c*h) - (f x + h*c*g x)| ≤ cost k h c x := by
  let u := fun t => x + c*t
  have du (t : ℝ) : HasDerivAt u c t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).const_add x)
  let P (t : ℝ) := f (u t) + (h - t)*c*g (u t)
  have pd (t : ℝ) : HasDerivAt P ((h - t)*k (u t)) t := by
    have H := ((hf (u t)).comp t (du t)).add
      ((((hasDerivAt_id' t).const_sub h).mul_const c).mul ((hg (u t)).comp t (du t)))
    have e : (h - t) * k (u t) = g (u t) * c +
        ((-1) * c * (g ∘ u) t + (h - t) * c * (k (u t) * c)) := by
      simp only [Function.comp_apply]
      linear_combination -(h - t) * k (u t) * hc
    rw [e]
    exact H
  have ct : Continuous (fun t => (h - t) * k (u t)) := by
    unfold u
    fun_prop
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun t _ => pd t) (ct.intervalIntegrable _ _)
  have H := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun t => (h-t) * k (u t)) hh
  rw [ht] at H
  have hh' : (∫ t in (0:ℝ)..h, |(h - t) * k (u t)|) = cost k h c x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    intro t ht
    dsimp
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  rw [hh'] at H
  simpa only [P,u,mul_zero,add_zero,sub_zero,sub_self,zero_mul] using H

theorem central {f g k : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k) {h : ℝ} (hh : 0 ≤ h)
    (x : ℝ) : 2*h*|g x| ≤ |f (x+h)| + |f (x-h)| + cost k h 1 x + cost k h (-1) x := by
  obtain ⟨hl,hu⟩ := abs_le.mp (difference hf hg hk hh (show (1:ℝ)^2 = 1 by norm_num) x)
  obtain ⟨hl',hu'⟩ := abs_le.mp (difference hf hg hk hh (show (-1:ℝ)^2 = 1 by norm_num) x)
  simp only [one_mul,neg_one_mul,mul_one,mul_neg,← sub_eq_add_neg] at hl hu hl' hu'
  rw [← abs_of_nonneg (show 0 ≤ 2*h by positivity), ← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu,hl',hu',le_abs_self (f (x+h)),neg_le_abs (f (x+h)),
    le_abs_self (f (x-h)),neg_le_abs (f (x-h))]

theorem scale_bound {f g k : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k)
    (fi : Integrable f) (gi : Integrable g) (ki : Integrable k)
    {h : ℝ} (hh : 0 ≤ h) :
    2*h*mass g ≤ 2*mass f + h^2*mass k := by
  obtain ⟨hl,el⟩ := cost_integral hk ki hh 1
  obtain ⟨hr,er⟩ := cost_integral hk ki hh (-1)
  have he := fi.abs.comp_add_right h
  have he' := fi.abs.comp_sub_right h
  have H := integral_mono (gi.abs.const_mul (2*h)) (((he.add he').add hl).add hr)
    (central hf hg hk hh)
  rw [integral_const_mul, integral_add' ((he.add he').add hl) hr,
    integral_add' (he.add he') hl, integral_add' he he',
    integral_add_right_eq_self (fun x => |f x|) h,
    integral_sub_right_eq_self (fun x => |f x|) h, el,er] at H
  unfold mass at *
  linarith only [H]

theorem optimize {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*b ≤ 2*a + t^2*d) : b^2 ≤ 2*a*d := by
  rcases hd.eq_or_lt with he|he
  · subst d
    rcases hb.eq_or_lt with e|e
    · simp [← e]
    have H := h ((|a|+1)/b) (by positivity)
    rw [mul_assoc, div_mul_cancel₀ _ e.ne'] at H
    linarith [le_abs_self a]
  · have H := h (b/d) (by positivity)
    field_simp at H
    linarith only [H]

/-- Sharp upper bound. Only continuity of the second derivative and
integrability of the three functions are needed. -/
theorem upper {f g k : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k)
    (fi : Integrable f) (gi : Integrable g) (ki : Integrable k) :
    mass g ^ 2 ≤ 2 * mass f * mass k :=
  optimize (mass_nonneg _) (mass_nonneg _) fun _ hh => scale_bound hf hg hk fi gi ki hh

theorem upper_compact {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    mass (deriv f) ^ 2 ≤ 2 * mass f * mass (deriv (deriv f)) := by
  obtain ⟨h0,h1⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨hd,h2⟩ := contDiff_infty_iff_deriv.mp h1
  exact upper (fun x => (h0 x).hasDerivAt) (fun x => (hd x).hasDerivAt) h2.continuous
    (hf.continuous.integrable_of_hasCompactSupport hs)
    (h1.continuous.integrable_of_hasCompactSupport hs.deriv)
    (h2.continuous.integrable_of_hasCompactSupport hs.deriv.deriv)

end
end SharpL1

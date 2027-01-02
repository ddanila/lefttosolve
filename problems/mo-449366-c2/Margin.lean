import Plane

/-!
For the Hessian of a separable function the deficit between its
Hilbert–Schmidt norm squared and its operator norm squared dominates
a nonnegative product. This makes the deficit easy to integrate.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2

variable {g : ℝ → ℝ} {a b c d : ℝ}

/-- Minimal stretch of the Hessian via diagonal dominance. -/
theorem stretch (a b c : ℝ) (v : E) :
    (max 0 (min |a| |c| - |b|) * ‖v‖)^2 ≤
      (a * X v + b * Y v)^2 + (b * X v + c * Y v)^2 := by
  let u := xy (a * X v) (c * Y v)
  let w := xy (b * Y v) (b * X v)
  have he : ‖u+w‖^2 = (a * X v + b * Y v)^2 + (b * X v + c * Y v)^2 := by
    rw [sq_coords,add_comm (b*X v)]
    rfl
  have hh : min |a| |c| * ‖v‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sq_coords,sq_coords]
    have h : 0 ≤ min |a| |c| := le_min (abs_nonneg _) (abs_nonneg _)
    have h1 := pow_le_pow_left₀ h (min_le_left _ _) 2
    have h2 := pow_le_pow_left₀ h (min_le_right _ _) 2
    rw [sq_abs] at h1 h2
    change _ ≤ (a * X v)^2 + (c * Y v)^2
    rw [mul_add,mul_pow,mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have hb : ‖w‖ = |b| * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg w) (by positivity)).mp
    rw [mul_pow,sq_abs,sq_coords,sq_coords]
    change (b * Y v)^2 + (b * X v)^2 = _
    ring
  rw [← he]
  apply pow_le_pow_left₀ (by positivity)
  have h := norm_le_norm_add_norm_sub (u+w) u
  rw [show (u+w) - u = w by abel,hb] at h
  rcases le_total 0 (min |a| |c| - |b|) with h1|h1
  · rw [max_eq_right h1,sub_mul]
    linarith only [h,hh]
  · rw [max_eq_left h1,zero_mul]
    exact norm_nonneg _

theorem op_bound (L : E →L[ℝ] E →L[ℝ] ℝ)
    (he : ∀ v w, L v w = (a * X v + b * Y v) * X w + (b * X v + c * Y v) * Y w) :
    ‖L‖^2 + max 0 (min |a| |c| - |b|)^2 ≤ a^2 + 2*b^2 + c^2 := by
  let t := max 0 (min |a| |c| - |b|)
  let A := a^2 + 2*b^2 + c^2 - t^2
  have ht : 0 ≤ t := le_max_left _ _
  have hu : t ≤ |a| := max_le (abs_nonneg _) (by
    linarith only [min_le_left |a| |c|,abs_nonneg b])
  have ha : 0 ≤ A := by
    have h := pow_le_pow_left₀ ht hu 2
    rw [sq_abs] at h
    unfold A
    linarith only [h,sq_nonneg b,sq_nonneg c]
  have H : ‖L‖ ≤ √A := by
    apply L.opNorm_le_bound (by positivity)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ha,linear_sq (L v) (he v),sq_coords]
    have h := stretch a b c (xy (-Y v) (X v))
    rw [mul_pow,sq_coords] at h
    change t^2*((-Y v)^2 + (X v)^2) ≤ (a*(-Y v)+b*X v)^2 + (b*(-Y v)+c*X v)^2 at h
    unfold A
    linarith only [h]
  exact le_sub_iff_add_le.mp ((pow_le_pow_left₀ (by positivity) H 2).trans_eq (Real.sq_sqrt ha))

def margin (g : ℝ → ℝ) (x : ℝ) :=
  max 0 (min |g x| |deriv (deriv g) x| - |deriv g x|)

theorem product_gap (g : ℝ → ℝ) (z : E) :
    bump (margin g) z ≤ max 0
      (min |prod (deriv (deriv g)) g z| |prod g (deriv (deriv g)) z| - |bump (deriv g) z|) := by
  let u (x : ℝ) := min |g x| |deriv (deriv g) x|
  let v (x : ℝ) := |deriv g x|
  have hu (x : ℝ) : 0 ≤ u x := le_min (abs_nonneg _) (abs_nonneg _)
  have hv (x : ℝ) : 0 ≤ v x := abs_nonneg _
  simp only [bump,prod,abs_mul]
  change max 0 (u (X z)-v (X z)) * max 0 (u (Y z)-v (Y z)) ≤ _
  rcases le_total (u (X z)) (v (X z)) with hx|hx
  · rw [max_eq_left (sub_nonpos.mpr hx),zero_mul]
    exact le_max_left _ _
  rcases le_total (u (Y z)) (v (Y z)) with hy|hy
  · rw [max_eq_left (sub_nonpos.mpr hy),mul_zero]
    exact le_max_left _ _
  rw [max_eq_right (sub_nonneg.mpr hx),max_eq_right (sub_nonneg.mpr hy)]
  apply le_trans _ (le_max_right _ _)
  apply le_sub_iff_add_le.mpr
  apply le_trans (b := u (X z) * u (Y z))
  · change _ + v (X z)*v (Y z) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hx (hv (Y z)),
      mul_le_mul_of_nonneg_left hy (hv (X z))]
  · exact le_min (mul_le_mul (min_le_right _ _) (min_le_left _ _) (hu _) (abs_nonneg _))
      (mul_le_mul (min_le_left _ _) (min_le_right _ _) (hu _) (abs_nonneg _))

theorem second (hg : ContDiff ℝ ∞ g) (z : E) :
    D (bump g) 2 z ^ 2 + bump (margin g) z ^ 2 ≤
      prod (deriv (deriv g)) g z ^ 2 + 2*bump (deriv g) z ^ 2 + prod g (deriv (deriv g)) z ^ 2 := by
  rw [D,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  have h : 0 ≤ bump (margin g) z := mul_nonneg (le_max_left _ _) (le_max_left _ _)
  exact (add_le_add le_rfl (pow_le_pow_left₀ h (product_gap g z) 2)).trans
    (op_bound _ (hessian hg z))

end Plane

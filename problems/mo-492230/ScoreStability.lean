import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MO492230

/-- Rounding each endpoint angle by at most ε changes the weighted score
by at most twice ε times the total edge weight. -/
theorem abs_score_sub_le {V E : Type*} [Fintype E]
    (source target : E → V) (w phase : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (θ ψ : V → ℝ) (ε : ℝ) (hε : ∀ v, |θ v - ψ v| ≤ ε) :
    |(∑ e, w e * Real.cos (phase e - θ (source e) + θ (target e))) -
      (∑ e, w e * Real.cos (phase e - ψ (source e) + ψ (target e)))| ≤
      (∑ e, w e) * (2 * ε) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw e)]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [show (phase e - θ (source e) + θ (target e)) -
      (phase e - ψ (source e) + ψ (target e)) =
      -(θ (source e) - ψ (source e)) + (θ (target e) - ψ (target e)) by ring]
  calc
    _ ≤ |-(θ (source e) - ψ (source e))| + |θ (target e) - ψ (target e)| := abs_add_le _ _
    _ ≤ 2 * ε := by
      rw [abs_neg, two_mul]
      exact add_le_add (hε _) (hε _)

noncomputable def unitPhase (z : ℂ) : ℂ := Complex.exp (z.arg * Complex.I)

private theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  simp [unitPhase, Complex.norm_exp, Complex.mul_re]

/-- The angular perturbation bound also covers a zero rounded inner product. -/
theorem norm_mul_phase_error_le (z w : ℂ) :
    ‖z‖ * ‖unitPhase z - unitPhase w‖ ≤ 2 * ‖z - w‖ := by
  have polar (v : ℂ) : (‖v‖ : ℂ) * unitPhase v = v :=
    Complex.norm_mul_exp_arg_mul_I v
  have he : (‖z‖ : ℂ) * (unitPhase z - unitPhase w) =
      (z - w) + ((‖w‖ : ℂ) - (‖z‖ : ℂ)) * unitPhase w := by
    rw [mul_sub, polar z, sub_mul, polar w]
    ring
  calc
    _ = ‖(‖z‖ : ℂ) * (unitPhase z - unitPhase w)‖ := by simp
    _ ≤ ‖z - w‖ + ‖((‖w‖ : ℂ) - (‖z‖ : ℂ)) * unitPhase w‖ := by
      rw [he]
      exact norm_add_le _ _
    _ ≤ 2 * ‖z - w‖ := by
      rw [norm_mul, norm_unitPhase, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, two_mul]
      exact add_le_add (le_refl _) ((abs_sub_comm _ _).le.trans (abs_norm_sub_norm_le z w))

/-- For a fixed offset, a cosine term changes by at most the chord length
between the unit phases. -/
theorem abs_cos_arg_add_sub_le (z w : ℂ) (offset : ℝ) :
    |Real.cos (z.arg + offset) - Real.cos (w.arg + offset)| ≤
      ‖unitPhase z - unitPhase w‖ := by
  let c := Complex.exp ((offset : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp, Complex.mul_re]
  have h (v : ℂ) : (unitPhase v * c).re = Real.cos (v.arg + offset) := by
    dsimp only [unitPhase, c]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  rw [← h z, ← h w, ← Complex.sub_re, ← sub_mul]
  simpa only [norm_mul, hc, mul_one] using Complex.abs_re_le_norm ((unitPhase z - unitPhase w) * c)

end MO492230

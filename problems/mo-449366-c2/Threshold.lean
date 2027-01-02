import Row

open MeasureTheory
open scoped ContDiff
namespace SharpL1
open OMA.S_mo_449366_c2
noncomputable section

/-- Identify the analytic quantities with the exact real-line terms
used by the Left to Solve formalization, at exponent one. -/
theorem norm_one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    lpNorm (D f j) 1 volume = mass (iteratedDeriv j f) := by
  have he : D f j = fun x => |iteratedDeriv j f x| := by
    funext x
    rw [D, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hc : Continuous (iteratedDeriv j f) :=
    (contDiff_infty.mp hf j).continuous_iteratedDeriv j le_rfl
  rw [he, lpNorm_one_eq_integral_norm hc.abs.aestronglyMeasurable]
  simp only [Real.norm_eq_abs,abs_abs,mass]

theorem exact_threshold (C : ℝ) :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      lpNorm (D f 1) 1 volume ^ 2 ≤
        C * lpNorm (D f 0) 1 volume * lpNorm (D f 2) 1 volume) ↔ 2 ≤ C := by
  rw [← iff_bound]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  rw [norm_one hf, norm_one hf, norm_one hf,
    iteratedDeriv_zero, iteratedDeriv_succ (n := 1), iteratedDeriv_one]

end
end SharpL1

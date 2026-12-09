import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Mo252391

/-- The diagonal factors in the triangular metric coordinates are positive. -/
theorem metric_pivots_pos (a b d : ℝ)
    (h : ∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < a * x ^ 2 + 2 * b * x * y + d * y ^ 2) :
    0 < a ∧ 0 < d - b ^ 2 / a := by
  have ha : 0 < a := by simpa using h 1 0 (by simp)
  have hp := h (-b / a) 1 (by simp)
  constructor
  · exact ha
  · convert hp using 1
    field_simp [ha.ne']
    ring

/-- The triangular coordinates convert the metric to the Euclidean scalar product. -/
theorem metric_coordinates_inner (a b d x y u v : ℝ)
    (ha : 0 < a) (hd : 0 < d - b ^ 2 / a) :
    (√a * x + b / √a * y) * (√a * u + b / √a * v) +
      (√(d - b ^ 2 / a) * y) * (√(d - b ^ 2 / a) * v) =
      a * x * u + b * x * v + b * y * u + d * y * v := by
  have hs : (√a) ^ 2 = a := Real.sq_sqrt ha.le
  have hs' : (√(d - b ^ 2 / a)) ^ 2 = d - b ^ 2 / a := Real.sq_sqrt hd.le
  have hroot : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  calc
    _ = (√a) ^ 2 * x * u + b * x * v + b * y * u +
        (b ^ 2 / (√a) ^ 2 + (√(d - b ^ 2 / a)) ^ 2) * y * v := by
      field_simp [hroot]
      ring
    _ = _ := by rw [hs, hs']; ring

end Mo252391

import Mathlib.Tactic

namespace A389392

/-- The generating function of the full-side and split counts, after
clearing the denominator in the statement. -/
theorem family_series_identity {K : Type*} [Field K] (x : K)
    (h₁ : 1 - x ≠ 0) (h₂ : 1 - x ^ 2 ≠ 0)
    (h₃ : 1 - x ^ 3 ≠ 0) (h₄ : 1 - x ^ 4 ≠ 0) (hthree : (3 : K) ≠ 0) :
    let fullSide := x / (3 * (1 - x)) * (x ^ 3 / (1 - x) ^ 3 - x ^ 3 / (1 - x ^ 3))
    let split := x ^ 4 / (1 - x) ^ 4 - 2 * x ^ 5 / ((1 - x ^ 2) * (1 - x ^ 3)) -
      2 * x ^ 4 / ((1 - x) * (1 - x ^ 3)) - x ^ 6 / (1 - x ^ 3) ^ 2 +
      x ^ 4 / (1 - x ^ 4) - x ^ 6 / ((1 - x ^ 4) * (1 - x ^ 2))
    (fullSide + split) * ((x ^ 2 + 1) * (x + 1) ^ 2 * (x ^ 2 + x + 1) ^ 2 * (x - 1) ^ 4) =
      x ^ 5 * (1 + 9 * x + 19 * x ^ 2 + 29 * x ^ 3 + 27 * x ^ 4 +
        14 * x ^ 5 + 3 * x ^ 6 - 6 * x ^ 7) := by
  dsimp only
  field_simp
  ring

end A389392

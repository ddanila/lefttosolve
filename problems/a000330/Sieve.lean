import Mathlib

namespace PyramidSearch

def sixfold (order n : ℤ) : ℤ :=
  n * (n + 1) * (order * n - (order - 3))

theorem pair_sum (order a b : ℤ) :
    sixfold order a + sixfold order b =
      sixfold order (a + b) - 3 * (order * (a + b) + 2) * (a * b) := by
  unfold sixfold
  ring

theorem cubic_divides (order a b c target : ℤ)
    (representation : sixfold order a + sixfold order b + sixfold order c = 6 * target) :
    order * (a + b) + 2 ∣
      (order * c + 1)^3 + (3 * order - order^2 - 3) * (order * c + 1) +
        6 - 9 * order + 3 * order^2 - 6 * order^2 * target := by
  rw [pair_sum] at representation
  refine ⟨3 * order^2 * a * b -
    ((order * (a + b))^2 + order * (a + b) + (3 - order) * order - 2), ?_⟩
  unfold sixfold at representation
  linear_combination order^2 * representation

#print axioms cubic_divides

end PyramidSearch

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

/-- Bounding every pair sum also bounds each coordinate, by symmetry. -/
theorem coordinate_bound_of_pair_sums (a b c bound : ℤ)
    (hab : 3 * |a + b| < 2 * (bound + 1))
    (hac : 3 * |a + c| < 2 * (bound + 1))
    (hbc : 3 * |b + c| < 2 * (bound + 1)) : |a| ≤ bound := by
  have identity : 2 * a = (a + b) + (a + c) - (b + c) := by ring
  have h := abs_add_le ((a + b) + (a + c)) (-(b + c))
  have hadd := abs_add_le (a + b) (a + c)
  rw [← sub_eq_add_neg, abs_neg, ← identity, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at h
  omega

#print axioms cubic_divides
#print axioms coordinate_bound_of_pair_sums

end PyramidSearch

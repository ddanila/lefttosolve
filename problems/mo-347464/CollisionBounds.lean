import Mathlib

namespace MO347464Audit

/-- After sorting the denominators of each pair, the larger minimum and
its partner are bounded in terms of the smaller minimum. -/
theorem collision_bounds {A B C D : ℚ}
    (hA : 0 < A) (hAC : A < C) (hCD : C ≤ D) (hB : 0 < B)
    (collision : (A + B) * C * D = (C + D) * A * B) :
    C < 2 * A ∧ (C - A) * D < A * C ∧
      B = A * C * D / (A * C - (C - A) * D) := by
  have hC : 0 < C := hA.trans hAC
  have hD : 0 < D := hC.trans_le hCD
  have equation : B * (A * C - (C - A) * D) = A * C * D := by
    linear_combination -collision
  have gap : 0 < A * C - (C - A) * D := by
    by_contra! h
    have nonpositive := mul_nonpos_of_nonneg_of_nonpos hB.le h
    have positive : 0 < A * C * D := by positivity
    linarith
  have product_le : (C - A) * C ≤ (C - A) * D :=
    mul_le_mul_of_nonneg_left hCD (sub_nonneg.mpr hAC.le)
  have hc : C < 2 * A := by
    have scaled : (C - A) * C < A * C := product_le.trans_lt (sub_pos.mp gap)
    have difference : C - A < A := (mul_lt_mul_iff_left₀ hC).mp scaled
    linarith
  exact ⟨hc, sub_pos.mp gap, (eq_div_iff gap.ne').2 equation⟩

/-- For fixed distinct minima, an integral collision gives a divisor
of the squared product of the minima. -/
theorem collision_divisor {A B C D : ℤ}
    (collision : (A + B) * C * D = (C + D) * A * B) :
    (A * C - (C - A) * D) ∣ (A * C) ^ 2 := by
  refine ⟨A * C + (C - A) * B, ?_⟩
  linear_combination (C - A) * collision

#print axioms collision_bounds
#print axioms collision_divisor

end MO347464Audit

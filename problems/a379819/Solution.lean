import Coefficients
import Rows

namespace A379819

open OMA.S_oeis_a379819

private theorem scale_cast (k : ℕ) : ((OMA.S_oeis_a379819.scale k : ℕ) : ℚ) = A379819.scale k := by
  induction k with
  | zero => simp [OMA.S_oeis_a379819.scale, A379819.scale]
  | succ k ih =>
    rw [OMA.S_oeis_a379819.scale, Finset.prod_range_succ]
    change ((OMA.S_oeis_a379819.scale k * ((k + 1) * (k + 2) + 1) : ℕ) : ℚ) = _
    push_cast
    rw [ih, A379819.scale, mul_comm]

private theorem source_residual {k : ℕ} {r : Fin k → ℚ}
    (hr : OMA.S_oeis_a379819.Fits k r) (n : ℕ) :
    residual k r n = normalization k * entry b n k :=
  residualValue_eq A379819Binary.binomialTransform A379819Binary.b_zero hr n

private theorem source_normalization {k : ℕ} {r : Fin k → ℚ}
    (hr : OMA.S_oeis_a379819.Fits k r) :
    residual k r (2 ^ k - 1) = normalization k := by
  rw [source_residual hr, entry_stirling A379819Binary.binomialTransform A379819Binary.b_zero,
    Nat.stirlingSecond_self, Nat.cast_one, mul_one]

private theorem source_triangle {k : ℕ} {r : Fin k → ℚ}
    (hr : OMA.S_oeis_a379819.Fits k r) (n : ℕ) :
    residual k r n / residual k r (2 ^ k - 1) = entry b n k := by
  rw [source_normalization hr, source_residual hr, mul_comm (normalization k),
    mul_div_cancel_right₀ _ (normalization_ne_zero k)]

end A379819

theorem OMA.solution : type_of% @OMA.S_oeis_a379819.main := by
  open OMA.S_oeis_a379819 in
  refine ⟨fun k => A379819.existsUnique_coefficients A379819Binary.binomialTransform
    A379819Binary.b_zero k, ?_, ?_, ?_⟩
  · intro k r hr
    rw [A379819.source_normalization hr, A379819.normalization, A379819.scale_cast]
  · intro n k r _ hr
    rw [A379819.source_triangle hr, A379819.entry_stirling A379819Binary.binomialTransform
      A379819Binary.b_zero]
  · intro n k r hk hr
    rw [A379819.source_triangle hr, A379819.source_row, if_pos (by omega), show
      weight n - (weight n - k) = k by omega]

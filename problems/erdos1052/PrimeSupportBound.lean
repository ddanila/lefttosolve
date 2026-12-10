import Mathlib

namespace Erdos1052.PrimeSupportBound

/-- The factor in the unitary-divisor sum after division by the prime power. -/
def ratio (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

theorem ratio_le_of_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    ratio y ≤ ratio x := by
  unfold ratio
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  exact add_le_add_right (one_div_le_one_div_of_le hx' hxy') 1

/-- A lower bound on each remaining prime power gives an upper bound on their product of ratios. -/
theorem product_le_pow {minimum : ℕ} (hmin : 0 < minimum) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, minimum ≤ x) :
    (xs.map ratio).prod ≤ ratio minimum ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hfirst := ratio_le_of_le hmin (hxs x (by simp))
      have htail := ih (fun y hy => hxs y (by simp [hy]))
      have hnonneg : 0 ≤ ratio x := by unfold ratio; positivity
      have hpow : 0 ≤ ratio minimum ^ xs.length := by unfold ratio; positivity
      simpa [pow_succ'] using (mul_le_mul_of_nonneg_left htail hnonneg).trans
        (mul_le_mul_of_nonneg_right hfirst hpow)

/-- Solve the final two rational factors by a divisor of the indicated product. -/
theorem pair_identity {x y numerator denominator : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : denominator ≠ 0)
    (h : (1 + 1 / x) * (1 + 1 / y) = numerator / denominator) :
    ((numerator - denominator) * x - denominator) *
      ((numerator - denominator) * y - denominator) = numerator * denominator := by
  field_simp at h
  linear_combination (denominator - numerator) * h

/-- An explicit finite upper bound for the monotone search cutoff. -/
theorem one_add_pow_le {z : ℚ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    (1 + z)^k ≤ 1 + (2^k - 1) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ (2 : ℚ)]
      have hk : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have hz2 : z*z ≤ z := by simpa using mul_le_mul_of_nonneg_left hz1 hz
      have h := mul_le_mul_of_nonneg_left hz2 (sub_nonneg.mpr hk)
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      nlinarith only [h]

end Erdos1052.PrimeSupportBound

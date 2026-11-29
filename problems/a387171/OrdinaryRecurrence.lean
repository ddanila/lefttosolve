import GeneratingFunction
import Mathlib.Tactic.Linarith

namespace A387171

open OMA.S_oeis_a387171 PowerSeries

private theorem expanded_denominator :
    denominator = 1+X-X^2-3*X^3-3*X^4+X^5+4*X^6+4*X^7+X^8-
      3*X^9-3*X^10-X^11+X^12+X^13 := by
  unfold denominator
  ring

theorem ordinary_recurrence (n : ℕ) (hn : 14 ≤ n) :
    (a n : ℤ) =
      -(a (n-1) : ℤ) + a (n-2) + 3*(a (n-3) : ℤ) + 3*(a (n-4) : ℤ) -
      a (n-5) - 4*(a (n-6) : ℤ) - 4*(a (n-7) : ℤ) - a (n-8) +
      3*(a (n-9) : ℤ) + 3*(a (n-10) : ℤ) + a (n-11) - a (n-12) - a (n-13) := by
  have const (k : ℕ) (p : Series) (r : ℕ) :
      coeff k ((r : Series)*p) = (r : ℚ)*coeff k p := by
    rw [← map_natCast (C : ℚ →+* Series) r, coeff_C_mul]
  have three (k : ℕ) (p : Series) : coeff k (3*p) = 3*coeff k p := const k p 3
  have four (k : ℕ) (p : Series) : coeff k (4*p) = 4*coeff k p := const k p 4
  have zero : coeff n numerator = 0 := by
    unfold numerator
    rw [coeff_X_pow_mul', if_pos (by omega : 4 ≤ n)]
    have out (r k : ℕ) (bound : k < n-4) : coeff (n-4) ((r : Series)*X^k) = 0 := by
      rw [const, coeff_X_pow, if_neg (ne_of_gt bound), mul_zero]
    have c0 : coeff (n-4) (3 : Series) = 0 := by simpa using out 3 0 (by omega)
    have c1 : coeff (n-4) (18*X : Series) = 0 := by simpa using out 18 1 (by omega)
    have c2 : coeff (n-4) (47*X^2 : Series) = 0 := out 47 2 (by omega)
    have c3 : coeff (n-4) (86*X^3 : Series) = 0 := out 86 3 (by omega)
    have c4 : coeff (n-4) (105*X^4 : Series) = 0 := out 105 4 (by omega)
    have c5 : coeff (n-4) (107*X^5 : Series) = 0 := out 107 5 (by omega)
    have c6 : coeff (n-4) (77*X^6 : Series) = 0 := out 77 6 (by omega)
    have c7 : coeff (n-4) (45*X^7 : Series) = 0 := out 45 7 (by omega)
    have c8 : coeff (n-4) (17*X^8 : Series) = 0 := out 17 8 (by omega)
    have c9 : coeff (n-4) (5*X^9 : Series) = 0 := out 5 9 (by omega)
    simp only [map_add, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, add_zero]
  have shiftOne : coeff n (X * generatingFunction) = (a (n-1) : ℚ) := by
    rw [← pow_one (X : Series), coeff_X_pow_mul', if_pos (by omega : 1 ≤ n)]
    simp only [generatingFunction, coeff_mk]
  have h := congrArg (coeff n) generating_function
  rw [expanded_denominator, zero] at h
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, three, four,
    shiftOne, coeff_X_pow_mul'] at h
  simp only [generatingFunction, coeff_mk] at h
  simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
    if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega),
    if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 13 ≤ n by omega)] at h
  have rational :
      (a n : ℚ) = -(a (n-1) : ℚ) + a (n-2) + 3*(a (n-3) : ℚ) +
      3*(a (n-4) : ℚ) - a (n-5) - 4*(a (n-6) : ℚ) - 4*(a (n-7) : ℚ) -
      a (n-8) + 3*(a (n-9) : ℚ) + 3*(a (n-10) : ℚ) + a (n-11) - a (n-12) - a (n-13) := by
    linarith
  exact_mod_cast rational

#print axioms ordinary_recurrence

end A387171

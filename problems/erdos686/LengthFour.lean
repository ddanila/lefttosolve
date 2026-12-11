import Mathlib

namespace Erdos686RatioFour

private theorem choose_four (n : ℕ) (hn : 4 ≤ n) :
    24 * (n.choose 4 : ℤ) = ((n : ℤ)^2 - 3 * n + 1)^2 - 1 := by
  have h := congrArg (fun m : ℕ => (m : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose n 4)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.sub_zero] at h
  norm_num [Nat.factorial] at h
  linear_combination -h

/-- Two nonzero binomial coefficients of length four cannot have ratio four. -/
theorem choose_four_ne_four_mul {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    b.choose 4 ≠ 4 * a.choose 4 := by
  intro eq
  have eqZ : (b.choose 4 : ℤ) = 4 * (a.choose 4 : ℤ) := by exact_mod_cast eq
  let x : ℤ := (a : ℤ)^2 - 3 * a + 1
  let y : ℤ := (b : ℤ)^2 - 3 * b + 1
  have aZ : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have bZ : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have hx : 5 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg (by omega : 0 ≤ (a : ℤ) - 4) (by omega : 0 ≤ (a : ℤ) + 1)]
  have hy : 5 ≤ y := by
    dsimp [y]
    nlinarith [mul_nonneg (by omega : 0 ≤ (b : ℤ) - 4) (by omega : 0 ≤ (b : ℤ) + 1)]
  have ha4 : 24 * (a.choose 4 : ℤ) = x^2 - 1 := choose_four a ha
  have hb4 : 24 * (b.choose 4 : ℤ) = y^2 - 1 := choose_four b hb
  have hprod : (2*x-y)*(2*x+y) = 3 := by linear_combination hb4 - 24 * eqZ - 4 * ha4
  by_cases h : 2*x ≤ y
  · have := mul_nonpos_of_nonpos_of_nonneg (show 2*x-y ≤ 0 by omega)
      (show 0 ≤ 2*x+y by omega)
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ 2*x-y by omega)
      (show 0 ≤ 2*x+y by omega)
    omega

#print axioms choose_four_ne_four_mul

end Erdos686RatioFour

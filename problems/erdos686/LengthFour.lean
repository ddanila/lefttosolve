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

/-- A square ratio at length four bounds the smaller binomial index. -/
theorem smaller_index_bound {a b m : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hm : 1 < m)
    (eq : b.choose 4 = m^2 * a.choose 4) :
    (a : ℤ)^2 - 3*a + 1 < m := by
  have eqZ : (b.choose 4 : ℤ) = (m : ℤ)^2 * (a.choose 4 : ℤ) := by
    exact_mod_cast eq
  let x : ℤ := (a : ℤ)^2 - 3*a + 1
  let y : ℤ := (b : ℤ)^2 - 3*b + 1
  have bZ : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have mZ : (1 : ℤ) < m := by exact_mod_cast hm
  have hy : 5 ≤ y := by
    dsimp [y]
    nlinarith [mul_nonneg (by omega : 0 ≤ (b : ℤ) - 4) (by omega : 0 ≤ (b : ℤ) + 1)]
  have ha4 : 24 * (a.choose 4 : ℤ) = x^2 - 1 := choose_four a ha
  have hb4 : 24 * (b.choose 4 : ℤ) = y^2 - 1 := choose_four b hb
  have hprod : ((m : ℤ)*x-y)*((m : ℤ)*x+y) = (m : ℤ)^2-1 := by
    linear_combination hb4 - 24 * eqZ - (m : ℤ)^2 * ha4
  by_contra! hmx
  change (m : ℤ) ≤ x at hmx
  have hle : (m : ℤ)^2 ≤ (m : ℤ)*x := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hmx (by omega)
  have hypos : 0 < (m : ℤ)*x+y := by nlinarith [sq_nonneg (m : ℤ)]
  have hfactor : 1 ≤ (m : ℤ)*x-y := by
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg
      (show (m : ℤ)*x-y ≤ 0 by omega) hypos.le
    rw [hprod] at H
    nlinarith
  have H := mul_le_mul_of_nonneg_right hfactor hypos.le
  rw [hprod, one_mul] at H
  linarith

private theorem index_expression_ge_five {a : ℕ} (ha : 4 ≤ a) :
    5 ≤ (a : ℤ)^2 - 3*a + 1 := by
  have aZ : (4 : ℤ) ≤ a := by exact_mod_cast ha
  nlinarith [mul_nonneg (by omega : 0 ≤ (a : ℤ) - 4) (by omega : 0 ≤ (a : ℤ) + 1)]

/-- Two nonzero binomial coefficients of length four cannot have ratio four. -/
theorem choose_four_ne_four_mul {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    b.choose 4 ≠ 4 * a.choose 4 := by
  intro eq
  have h := smaller_index_bound ha hb (by decide : 1 < (2 : ℕ)) eq
  change (a : ℤ)^2 - 3*a + 1 < 2 at h
  linarith [index_expression_ge_five ha]

/-- Two nonzero binomial coefficients of length four cannot have ratio 25. -/
theorem choose_four_ne_twenty_five_mul {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    b.choose 4 ≠ 25 * a.choose 4 := by
  intro eq
  have h := smaller_index_bound ha hb (by decide : 1 < (5 : ℕ)) eq
  norm_num at h
  exact (not_lt_of_ge (index_expression_ge_five ha)) h

#print axioms choose_four_ne_four_mul
#print axioms choose_four_ne_twenty_five_mul

end Erdos686RatioFour

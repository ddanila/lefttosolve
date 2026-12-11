import Mathlib

open scoped BigOperators

namespace A228947

theorem local_sum_mod_eight (p : ZMod 8) (hp : p ^ 2 = 1) (a : ℕ) :
    (∑ j ∈ Finset.range (2 * a + 1), p ^ j) = 1 + (a : ZMod 8) * (1 + p) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have heven : p ^ (2 * a) = 1 := by rw [pow_mul, hp, one_pow]
    have hodd : p ^ (2 * a + 1) = p := by simp [pow_succ, heven]
    have hnext : p ^ (2 * a + 2) = 1 := by rw [pow_add, heven, hp, one_mul]
    rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd, hnext]
    push_cast
    ring

theorem sigma_square_mod_eight (m : ℕ) (hm : m ≠ 0)
    (hsquare : ∀ p ∈ m.primeFactors, (p : ZMod 8) ^ 2 = 1) :
    (ArithmeticFunction.sigma 1 (m ^ 2) : ZMod 8) =
      ∏ p ∈ m.primeFactors, (1 + (m.factorization p : ZMod 8) * (1 + p)) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero _ hm)]
  simp only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, mul_one,
    Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.prod_congr rfl fun p hp =>
    local_sum_mod_eight (p : ZMod 8) (hsquare p hp) (m.factorization p)

end A228947

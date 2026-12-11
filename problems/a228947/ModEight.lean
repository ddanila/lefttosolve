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

theorem odd_square_mod_eight {n : ℕ} (hn : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := hn
  have hb : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have ho : n % 8 % 2 = 1 := by omega
  rw [← ZMod.natCast_mod n 8]
  generalize n % 8 = r at *
  interval_cases r <;> first | contradiction | decide

theorem totient_square_dvd_eight {m : ℕ} (hm : Odd m) (hcard : 3 ≤ m.primeFactors.card) :
    8 ∣ (m ^ 2).totient := by
  rw [Nat.totient_eq_prod_factorization (pow_ne_zero _ (show m ≠ 0 by obtain ⟨k, hk⟩ := hm; omega))]
  change 8 ∣ ∏ p ∈ (m ^ 2).primeFactors,
    p ^ ((m ^ 2).factorization p - 1) * (p - 1)
  simp only [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0)]
  have hdiv : (∏ _p ∈ m.primeFactors, 2) ∣
      ∏ p ∈ m.primeFactors, p ^ ((m ^ 2).factorization p - 1) * (p - 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hodd : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ := hodd
    exact dvd_mul_of_dvd_right (show 2 ∣ p - 1 from ⟨k, by omega⟩) _
  exact (show 8 ∣ ∏ _p ∈ m.primeFactors, 2 by
    rw [Finset.prod_const]
    exact pow_dvd_pow _ hcard).trans hdiv

theorem equation_forces_mod_eight {m : ℕ} (hm : Odd m) (hcard : 3 ≤ m.primeFactors.card)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    (∏ p ∈ m.primeFactors, (1 + (m.factorization p : ZMod 8) * (1 + p))) = 1 := by
  rw [← sigma_square_mod_eight m (show m ≠ 0 by obtain ⟨k, hk⟩ := hm; omega)
    (fun p hp => odd_square_mod_eight (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))), heq]
  push_cast
  have hzero : (Nat.totient (m ^ 2) : ZMod 8) = 0 := by
    rw [← ZMod.natCast_mod (Nat.totient (m ^ 2)) 8,
      Nat.mod_eq_zero_of_dvd (totient_square_dvd_eight hm hcard), Nat.cast_zero]
  rw [odd_square_mod_eight hm, hzero, add_zero]

end A228947

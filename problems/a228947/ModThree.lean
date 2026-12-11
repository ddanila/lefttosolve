import ModEight

namespace A228947

/-- If 3 divides the base, some other prime supplies a factor of 3 to the divisor sum.
Its residue and its exponent in the base both equal 1 modulo 3. -/
theorem equation_forces_mod_three_source {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1 := by
  have hmem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm⟩
  obtain ⟨p, hp, _, hdiv⟩ := supported_prime_has_divisor_source hm hmem heq
  let k := 2 * m.factorization p + 1
  have hsum : (∑ j ∈ Finset.range k, (p : ZMod 3) ^ j) = 0 := by
    have hz : ((∑ j ∈ Finset.range k, p ^ j : ℕ) : ZMod 3) = 0 := by
      rw [← ZMod.natCast_mod _ 3, Nat.mod_eq_zero_of_dvd hdiv, Nat.cast_zero]
    exact_mod_cast hz
  have hpow : (p : ZMod 3) ^ k = 1 := by
    have h := geom_sum_mul (p : ZMod 3) k
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hpmod : p % 3 = 1 := by
    have hpbound : p % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [← ZMod.natCast_mod p 3] at hpow
    generalize p % 3 = r at hpow hpbound ⊢
    interval_cases r
    · simp [zero_pow (show k ≠ 0 by dsimp [k]; omega)] at hpow
    · rfl
    · have htwo : ((2 : ℕ) : ZMod 3) = -1 := by decide
      rw [htwo, (show Odd k from ⟨m.factorization p, rfl⟩).neg_one_pow] at hpow
      exact False.elim ((by decide : (-1 : ZMod 3) ≠ 1) hpow)
  have hpcast : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3, hpmod, Nat.cast_one]
  rw [hpcast] at hsum
  have hk : (k : ZMod 3) = 0 := by simpa using hsum
  have hkmod : k % 3 = 0 := by simpa using congrArg ZMod.val hk
  refine ⟨p, hp, hpmod, ?_⟩
  dsimp [k] at hkmod
  omega

end A228947

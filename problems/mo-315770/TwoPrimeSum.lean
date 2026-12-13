import RectangleProof

/-! Apply the checked rectangle theorem directly to the original divisor sum.
The coprime decomposition follows @jangsa's mo-315770.R2. -/

theorem two_prime_sum (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (ha : 0 < a) (hb : 0 < b) (z : ℤ) :
    (∑ d ∈ (p^a*q^b).divisors, (1 : ℚ) / ((d : ℚ) + 1)) ≠ z := by
  have hc : Nat.Coprime (p^a) (q^b) :=
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow _ _
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hc.mul_injOn_divisors,
    Finset.sum_product, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.sum_divisors_prime_pow hq, Nat.cast_mul, Nat.cast_pow]
  exact OMA.solution p q a b hp hq hlt ha hb z

#print axioms two_prime_sum

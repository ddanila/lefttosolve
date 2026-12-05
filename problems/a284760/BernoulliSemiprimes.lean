import AlignmentBounds

namespace OMA.A284760

open Finset

theorem cofactor_bernoulli_index (c p : ℕ) (hc : 3 ≤ c) (hp : 1 ≤ p) :
    (c * p - 3) % (p - 1) = (c - 3) % (p - 1) := by
  have hle : c ≤ c * p := by simpa using Nat.mul_le_mul_left c hp
  have he : c * p - 3 = (c - 3) + c * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [he, Nat.mul_comm c, Nat.add_mul_mod_self_left]

/-- The two Bernoulli conditions characterize quartic vanishing at
a product of distinct odd primes. -/
theorem quartic_zero_two_distinct_primes_iff_bernoulli (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) :
    (p * q) ^ 4 ∣ (∑ i ∈ Ico 1 (p * q), i ^ (p * q - 2)) ↔
      bernoulliCubeAdmissible p ((q - 3) % (p - 1)) ∧ bernoulliCubeAdmissible q (p - 3) := by
  let n := p * q
  have hn : 7 ≤ n :=
    (by decide : 7 ≤ 5 * 5).trans (Nat.mul_le_mul hp5 (by omega))
  have ho : Odd n :=
    (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hs : Squarefree n :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq))).mpr
      ⟨hp.squarefree, hq.squarefree⟩
  have hcp : (n - 3) % (p - 1) = (q - 3) % (p - 1) := by
    rw [show n = q * p by exact Nat.mul_comm p q]
    exact cofactor_bernoulli_index q p (by omega) hp.one_le
  have hcq : (n - 3) % (q - 1) = p - 3 :=
    (cofactor_bernoulli_index p q (by omega) hq.one_le).trans (Nat.mod_eq_of_lt (by omega))
  rw [quartic_zero_iff_squarefree_bernoulli_tests n hn ho hs]
  constructor
  · intro h
    exact ⟨hcp ▸ (h p hp (dvd_mul_right p q)).2, hcq ▸ (h q hq (dvd_mul_left q p)).2⟩
  · rintro ⟨hap, haq⟩ a ha had
    rcases ha.dvd_mul.mp had with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hp).mp h
      exact ⟨hp5, hcp.symm ▸ hap⟩
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hq).mp h
      exact ⟨by omega, hcq.symm ▸ haq⟩

/-- With the smaller prime fixed, the unaligned semiprime
counterexamples are exactly a finite search among Bernoulli factors. -/
theorem semiprime_counterexample_iff_bernoulli_candidates (p : ℕ)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ q : ℕ, q.Prime ∧ p < q ∧
      (p * q) ^ 4 ∣ (∑ i ∈ Ico 1 (p * q), i ^ (p * q - 2)) ∧
      ¬ ∃ d : ℕ, 1 < d ∧ d ∣ p * q ∧ d < p * q ∧
        (∀ a : ℕ, a.Prime → a ∣ d →
          p * q ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
    (∃ q ∈ (bernoulli (p - 3)).num.natAbs.primeFactors, p < q ∧
      bernoulliCubeAdmissible p ((q - 3) % (p - 1)) ∧ bernoulliCubeAdmissible q (p - 3) ∧
      ¬ q ≡ 1 [MOD p - 1]) := by
  constructor
  · rintro ⟨q, hq, hpq, hd, hno⟩
    have hm : q ∈ (bernoulli (p - 3)).num.natAbs.primeFactors := by
      have ho := hp.odd_of_ne_two (by omega)
      rcases mem_union.mp (prime_mem_cofactor_candidates p q ho hq hp5 hd) with h | h
      · have hb := mem_range.mp (mem_filter.mp h).1
        omega
      · exact h
    obtain ⟨h₁, h₂⟩ := (quartic_zero_two_distinct_primes_iff_bernoulli p q hp hq hp5 hpq).mp hd
    exact ⟨q, hm, hpq, h₁, h₂, fun h => hno ((semiprime_aligned_divisor_iff p q hp hq hpq).mpr h)⟩
  · rintro ⟨q, hm, hpq, h₁, h₂, hno⟩
    have hq := Nat.prime_of_mem_primeFactors hm
    exact ⟨q, hq, hpq, (quartic_zero_two_distinct_primes_iff_bernoulli p q hp hq hp5 hpq).mpr ⟨h₁, h₂⟩,
      fun h => hno ((semiprime_aligned_divisor_iff p q hp hq hpq).mp h)⟩

end OMA.A284760

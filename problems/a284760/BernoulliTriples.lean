import BernoulliSemiprimes

namespace OMA.A284760

open Finset

/-- At three distinct odd primes, quartic vanishing is equivalent to
the three Bernoulli tests at the reduced cofactor indices. -/
theorem quartic_zero_three_distinct_primes_iff_bernoulli (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) :
    (p * q * r) ^ 4 ∣ (∑ i ∈ Ico 1 (p * q * r), i ^ (p * q * r - 2)) ↔
      bernoulliCubeAdmissible p ((q * r - 3) % (p - 1)) ∧
        bernoulliCubeAdmissible q ((p * r - 3) % (q - 1)) ∧
        bernoulliCubeAdmissible r ((p * q - 3) % (r - 1)) := by
  let n := p * q * r
  have hn : 7 ≤ n :=
    (by decide : 7 ≤ 5 * 5 * 5).trans (Nat.mul_le_mul (Nat.mul_le_mul hp5 (by omega)) (by omega))
  have ho : Odd n :=
    ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))).mul (hr.odd_of_ne_two (by omega))
  have hs : Squarefree n := by
    apply (Nat.squarefree_mul_iff).mpr
    have hc₁ := (Nat.coprime_primes hp hq).mpr (by omega)
    have hc₂ := (Nat.coprime_primes hp hr).mpr (by omega)
    have hc₃ := (Nat.coprime_primes hq hr).mpr (by omega)
    exact ⟨hc₂.mul_left hc₃, (Nat.squarefree_mul hc₁).mpr ⟨hp.squarefree, hq.squarefree⟩,
      hr.squarefree⟩
  have hcp : (n - 3) % (p - 1) = (q * r - 3) % (p - 1) := by
    rw [show n = q * r * p by dsimp [n]; ac_rfl]
    exact cofactor_bernoulli_index _ _ ((by decide : 3 ≤ 5 * 5).trans (Nat.mul_le_mul (by omega) (by omega))) hp.one_le
  have hcq : (n - 3) % (q - 1) = (p * r - 3) % (q - 1) := by
    rw [show n = p * r * q by dsimp [n]; ac_rfl]
    exact cofactor_bernoulli_index _ _ ((by decide : 3 ≤ 5 * 5).trans (Nat.mul_le_mul hp5 (by omega))) hq.one_le
  have hcr : (n - 3) % (r - 1) = (p * q - 3) % (r - 1) :=
    cofactor_bernoulli_index _ _ ((by decide : 3 ≤ 5 * 5).trans (Nat.mul_le_mul hp5 (by omega))) hr.one_le
  have hpd : p ∣ n := (dvd_mul_right p q).trans (dvd_mul_right _ r)
  have hqd : q ∣ n := (dvd_mul_left q p).trans (dvd_mul_right _ r)
  have hrd : r ∣ n := dvd_mul_left r _
  rw [quartic_zero_iff_squarefree_bernoulli_tests n hn ho hs]
  constructor
  · intro h
    exact ⟨hcp ▸ (h p hp hpd).2, hcq ▸ (h q hq hqd).2, hcr ▸ (h r hr hrd).2⟩
  · rintro ⟨hap, haq, har⟩ a ha had
    rcases (ha.dvd_mul.mp had) with h | h
    · rcases ha.dvd_mul.mp h with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hp).mp h
        exact ⟨hp5, hcp.symm ▸ hap⟩
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hq).mp h
        exact ⟨by omega, hcq.symm ▸ haq⟩
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hr).mp h
      exact ⟨by omega, hcr.symm ▸ har⟩

/-- With the two smaller primes fixed and r > p*q, the unaligned
three-prime counterexamples are exactly a finite Bernoulli search. -/
theorem dominant_triple_counterexample_iff_bernoulli_candidates (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) :
    (∃ r : ℕ, r.Prime ∧ p * q < r ∧
      (p * q * r) ^ 4 ∣ (∑ i ∈ Ico 1 (p * q * r), i ^ (p * q * r - 2)) ∧
      ¬ ∃ d : ℕ, 1 < d ∧ d ∣ p * q * r ∧ d < p * q * r ∧
        (∀ a : ℕ, a.Prime → a ∣ d →
          p * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
    (∃ r ∈ (bernoulli (p * q - 3)).num.natAbs.primeFactors, p * q < r ∧
      bernoulliCubeAdmissible p ((q * r - 3) % (p - 1)) ∧
      bernoulliCubeAdmissible q ((p * r - 3) % (q - 1)) ∧
      bernoulliCubeAdmissible r ((p * q - 3) % (r - 1)) ∧
      ¬ (alignedCofactorModulus p ∣ q * r - 1 ∨ alignedCofactorModulus q ∣ p * r - 1 ∨
        alignedCofactorModulus (p * q) ∣ r - 1)) := by
  have hql : q ≤ p * q := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right q hp.one_le
  constructor
  · rintro ⟨r, hr, hprod, hd, hno⟩
    have hqr := hql.trans_lt hprod
    have ho := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
    have h5 : 5 ≤ p * q :=
      (by decide : 5 ≤ 5 * 5).trans (Nat.mul_le_mul hp5 (by omega))
    have hm := prime_mem_cofactor_candidates (p * q) r ho hr h5 hd
    have hm' : r ∈ (bernoulli (p * q - 3)).num.natAbs.primeFactors := by
      rcases mem_union.mp hm with h | h
      · have hb := mem_range.mp (mem_filter.mp h).1
        omega
      · exact h
    obtain ⟨h₁, h₂, h₃⟩ :=
      (quartic_zero_three_distinct_primes_iff_bernoulli p q r hp hq hr hp5 hpq hqr).mp hd
    exact ⟨r, hm', hprod, h₁, h₂, h₃, fun h =>
      hno ((three_prime_dominant_factor_alignment_iff p q r hp hq hr hpq hqr hprod).mpr h)⟩
  · rintro ⟨r, hm, hprod, h₁, h₂, h₃, hno⟩
    have hr := Nat.prime_of_mem_primeFactors hm
    have hqr := hql.trans_lt hprod
    exact ⟨r, hr, hprod,
      (quartic_zero_three_distinct_primes_iff_bernoulli p q r hp hq hr hp5 hpq hqr).mpr
        ⟨h₁, h₂, h₃⟩,
      fun h => hno ((three_prime_dominant_factor_alignment_iff p q r hp hq hr hpq hqr hprod).mp h)⟩

/-- For fixed smaller primes, all unaligned three-prime
counterexamples can be screened in one explicit finite set. -/
theorem three_prime_counterexample_iff_bernoulli_candidates (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) :
    let candidates := ((Ioc q (p * q)).filter Nat.Prime) ∪
      (bernoulli (p * q - 3)).num.natAbs.primeFactors
    (∃ r : ℕ, r.Prime ∧ q < r ∧
      (p * q * r) ^ 4 ∣ (∑ i ∈ Ico 1 (p * q * r), i ^ (p * q * r - 2)) ∧
      ¬ ∃ d : ℕ, 1 < d ∧ d ∣ p * q * r ∧ d < p * q * r ∧
        (∀ a : ℕ, a.Prime → a ∣ d →
          p * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
    (∃ r ∈ candidates, q < r ∧
      bernoulliCubeAdmissible p ((q * r - 3) % (p - 1)) ∧
      bernoulliCubeAdmissible q ((p * r - 3) % (q - 1)) ∧
      bernoulliCubeAdmissible r ((p * q - 3) % (r - 1)) ∧
      ¬ (alignedCofactorModulus p ∣ q * r - 1 ∨ alignedCofactorModulus q ∣ p * r - 1 ∨
        alignedCofactorModulus r ∣ p * q - 1 ∨ alignedCofactorModulus (p * q) ∣ r - 1 ∨
        alignedCofactorModulus (p * r) ∣ q - 1)) := by
  let candidates := ((Ioc q (p * q)).filter Nat.Prime) ∪
    (bernoulli (p * q - 3)).num.natAbs.primeFactors
  have ha (r : ℕ) (hr : r.Prime) (hqr : q < r) :
      (∃ d : ℕ, 1 < d ∧ d ∣ p * q * r ∧ d < p * q * r ∧
        (∀ a : ℕ, a.Prime → a ∣ d →
          p * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
      (alignedCofactorModulus p ∣ q * r - 1 ∨ alignedCofactorModulus q ∣ p * r - 1 ∨
        alignedCofactorModulus r ∣ p * q - 1 ∨ alignedCofactorModulus (p * q) ∣ r - 1 ∨
        alignedCofactorModulus (p * r) ∣ q - 1) := by
    rw [three_prime_aligned_divisor_iff p q r hp hq hr]
    simp only [three_prime_top_pair_not_aligned p q r hp hq hr hpq hqr, or_false]
  constructor
  · rintro ⟨r, hr, hqr, hd, hno⟩
    have hm : r ∈ candidates := by
      have ho := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
      have h5 : 5 ≤ p * q :=
        (by decide : 5 ≤ 5 * 5).trans (Nat.mul_le_mul hp5 (by omega))
      rcases mem_union.mp (prime_mem_cofactor_candidates (p * q) r ho hr h5 hd) with h | h
      · have hb := mem_range.mp (mem_filter.mp h).1
        exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqr, by omega⟩, hr⟩))
      · exact mem_union.mpr (Or.inr h)
    obtain ⟨h₁, h₂, h₃⟩ :=
      (quartic_zero_three_distinct_primes_iff_bernoulli p q r hp hq hr hp5 hpq hqr).mp hd
    exact ⟨r, hm, hqr, h₁, h₂, h₃, fun h => hno ((ha r hr hqr).mpr h)⟩
  · rintro ⟨r, hm, hqr, h₁, h₂, h₃, hno⟩
    have hr : r.Prime := by
      rcases mem_union.mp hm with h | h
      · exact (mem_filter.mp h).2
      · exact Nat.prime_of_mem_primeFactors h
    exact ⟨r, hr, hqr,
      (quartic_zero_three_distinct_primes_iff_bernoulli p q r hp hq hr hp5 hpq hqr).mpr
        ⟨h₁, h₂, h₃⟩, fun h => hno ((ha r hr hqr).mp h)⟩

end OMA.A284760

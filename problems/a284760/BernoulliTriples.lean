import QuarticPairing

namespace OMA.A284760

open Finset

private theorem cofactor_bernoulli_index (c p : ℕ) (hc : 3 ≤ c) (hp : 1 ≤ p) :
    (c * p - 3) % (p - 1) = (c - 3) % (p - 1) := by
  have hle : c ≤ c * p := by simpa using Nat.mul_le_mul_left c hp
  have he : c * p - 3 = (c - 3) + c * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [he, Nat.mul_comm c, Nat.add_mul_mod_self_left]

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

end OMA.A284760

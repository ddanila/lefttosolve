import Factor6263PairCertificates516455477
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [516455477, 517689091) with
-- screen_6263_prime_pairs.py 11003 517689091 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum338596801_4100_18401
import ModularSum340144249_7000_18443
import ModularSum367910761_13238_19181
import ModularSum421111441_19324_20521
import ModularSum450330841_20588_21221

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 516455477 517689091 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 516455477 517689091 primePairCandidates672272297 =
      [(18401, 2), (18443, 2), (19181, 2), (20521, 2), (21221, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 18401 + 6262 * 2 = 28081 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18401, modularPower (18401 ^ 2) i 4100) % 18401 ^ 2 = 258202832 := by
      rw [show (18401 : ℕ) ^ 2 = 338596801 by decide]
      exact ModularSum338596801_4100_18401.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18401 28081 4100 258202832
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18443 + 6262 * 2 = 28069 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18443, modularPower (18443 ^ 2) i 7000) % 18443 ^ 2 = 296213023 := by
      rw [show (18443 : ℕ) ^ 2 = 340144249 by decide]
      exact ModularSum340144249_7000_18443.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18443 28069 7000 296213023
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 19181 + 6262 * 2 = 26927 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19181, modularPower (19181 ^ 2) i 13238) % 19181 ^ 2 = 363767665 := by
      rw [show (19181 : ℕ) ^ 2 = 367910761 by decide]
      exact ModularSum367910761_13238_19181.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19181 26927 13238 363767665
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20521 + 6262 * 2 = 25169 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20521, modularPower (20521 ^ 2) i 19324) % 20521 ^ 2 = 280747801 := by
      rw [show (20521 : ℕ) ^ 2 = 421111441 by decide]
      exact ModularSum421111441_19324_20521.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20521 25169 19324 280747801
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 21221 + 6262 * 2 = 24337 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21221, modularPower (21221 ^ 2) i 20588) % 21221 ^ 2 = 218406532 := by
      rw [show (21221 : ℕ) ^ 2 = 450330841 by decide]
      exact ModularSum450330841_20588_21221.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21221 24337 20588 218406532
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_517689091 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    517689091 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 516455477 517689091 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_516455477 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_517689091 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 517689091)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 517689091 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 517689091 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_517689091 hz

end OMA.A284760

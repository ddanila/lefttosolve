import Factor6263PairCertificates525792119
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [525792119, 527445287) with
-- screen_6263_prime_pairs.py 11003 527445287 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum131997121_7858_11489
import ModularSum287065249_1052_16943
import ModularSum420537049_19620_20507

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 525792119 527445287 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 525792119 527445287 primePairCandidates672272297 =
      [(11489, 5), (16943, 3), (20507, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 11489 + 6262 * 5 = 45779 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11489, modularPower (11489 ^ 2) i 7858) % 11489 ^ 2 = 11259220 := by
      rw [show (11489 : ℕ) ^ 2 = 131997121 by decide]
      exact ModularSum131997121_7858_11489.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11489 45779 7858 11259220
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16943 + 6262 * 3 = 31033 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16943, modularPower (16943 ^ 2) i 1052) % 16943 ^ 2 = 204502010 := by
      rw [show (16943 : ℕ) ^ 2 = 287065249 by decide]
      exact ModularSum287065249_1052_16943.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16943 31033 1052 204502010
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20507 + 6262 * 2 = 25643 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20507, modularPower (20507 ^ 2) i 19620) % 20507 ^ 2 = 304980104 := by
      rw [show (20507 : ℕ) ^ 2 = 420537049 by decide]
      exact ModularSum420537049_19620_20507.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20507 25643 19620 304980104
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_527445287 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    527445287 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 525792119 527445287 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_525792119 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_527445287 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 527445287)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 527445287 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 527445287 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_527445287 hz

end OMA.A284760

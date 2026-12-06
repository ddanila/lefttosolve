import Factor6263PairCertificates209918053
import Factor6263PairScreen272543587
import PrimeBatch9600
-- Generate modular sums for products in [209918053, 213625157) with
-- screen_6263_prime_pairs.py 9601 213625157 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum93103201_4430_9649
import ModularSum105247081_7176_10259
import ModularSum126405049_8428_11243
import ModularSum130804969_2708_11437
import ModularSum153091129_2288_12373
import ModularSum163609681_8896_12791
import ModularSum198330889_7750_14083

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9601 209918053 213625157 primePairCandidates272543587) :
    let r := partnerAtLeast 9601 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9601 209918053 213625157 primePairCandidates272543587 =
      [(9649, 1), (10259, 1), (11243, 1), (11437, 1), (12373, 1), (12791, 1), (14083, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9601 9649 + 6262 * 1 = 21991 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9649, modularPower (9649 ^ 2) i 4430) % 9649 ^ 2 = 53011606 := by
      rw [show (9649 : ℕ) ^ 2 = 93103201 by decide]
      exact ModularSum93103201_4430_9649.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9649 21991 4430 53011606
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10259 + 6262 * 1 = 20753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10259, modularPower (10259 ^ 2) i 7176) % 10259 ^ 2 = 22231253 := by
      rw [show (10259 : ℕ) ^ 2 = 105247081 by decide]
      exact ModularSum105247081_7176_10259.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10259 20753 7176 22231253
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11243 + 6262 * 1 = 18671 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11243, modularPower (11243 ^ 2) i 8428) % 11243 ^ 2 = 36000086 := by
      rw [show (11243 : ℕ) ^ 2 = 126405049 by decide]
      exact ModularSum126405049_8428_11243.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11243 18671 8428 36000086
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11437 + 6262 * 1 = 18397 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11437, modularPower (11437 ^ 2) i 2708) % 11437 ^ 2 = 83776025 := by
      rw [show (11437 : ℕ) ^ 2 = 130804969 by decide]
      exact ModularSum130804969_2708_11437.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11437 18397 2708 83776025
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12373 + 6262 * 1 = 16981 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12373, modularPower (12373 ^ 2) i 2288) % 12373 ^ 2 = 13276229 := by
      rw [show (12373 : ℕ) ^ 2 = 153091129 by decide]
      exact ModularSum153091129_2288_12373.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12373 16981 2288 13276229
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12791 + 6262 * 1 = 16453 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12791, modularPower (12791 ^ 2) i 8896) % 12791 ^ 2 = 93642911 := by
      rw [show (12791 : ℕ) ^ 2 = 163609681 by decide]
      exact ModularSum163609681_8896_12791.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12791 16453 8896 93642911
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 14083 + 6262 * 0 = 15149 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14083, modularPower (14083 ^ 2) i 7750) % 14083 ^ 2 = 44755774 := by
      rw [show (14083 : ℕ) ^ 2 = 198330889 by decide]
      exact ModularSum198330889_7750_14083.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14083 15149 7750 44755774
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_213625157 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    213625157 ≤ q * r := by
  have hqlo : 9601 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9601 272543587 3454 3 209918053 213625157 primePairCandidates272543587
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage272543587 quartic_zero_three_prime_product_ge_209918053 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_213625157 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 213625157)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 213625157 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 213625157 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_213625157 hz

end OMA.A284760

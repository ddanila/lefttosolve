import Factor6263PairCertificates213625157
import Factor6263PairScreen272543587
import PrimeBatch9600
-- Generate modular sums for products in [213625157, 223969981) with
-- screen_6263_prime_pairs.py 9601 223969981 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum94926049_206_9743
import ModularSum106357969_4646_10313
import ModularSum107267449_6614_10357
import ModularSum113571649_6110_10657
import ModularSum113699569_6550_10663
import ModularSum119661721_7774_10939
import ModularSum123587689_8088_11117
import ModularSum136913401_11188_11701
import ModularSum144985681_5980_12041
import ModularSum148766809_9620_12197
import ModularSum149842081_10370_12241
import ModularSum168454441_3550_12979
import ModularSum177129481_496_13309
import ModularSum177875569_6456_13337
import ModularSum194965369_10804_13963
import ModularSum208022929_2746_14423

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9601 213625157 223969981 primePairCandidates272543587) :
    let r := partnerAtLeast 9601 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9601 213625157 223969981 primePairCandidates272543587 =
      [(9743, 2), (10313, 1), (10357, 1), (10657, 1), (10663, 1), (10939, 1), (11117, 1), (11701,
       1), (12041, 1), (12197, 1), (12241, 1), (12979, 1), (13309, 1), (13337, 1), (13963, 0),
       (14423, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9601 9743 + 6262 * 2 = 22651 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9743, modularPower (9743 ^ 2) i 206) % 9743 ^ 2 = 31304259 := by
      rw [show (9743 : ℕ) ^ 2 = 94926049 by decide]
      exact ModularSum94926049_206_9743.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9743 22651 206 31304259
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10313 + 6262 * 1 = 20903 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10313, modularPower (10313 ^ 2) i 4646) % 10313 ^ 2 = 237199 := by
      rw [show (10313 : ℕ) ^ 2 = 106357969 by decide]
      exact ModularSum106357969_4646_10313.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10313 20903 4646 237199
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10357 + 6262 * 1 = 21391 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10357, modularPower (10357 ^ 2) i 6614) % 10357 ^ 2 = 74145763 := by
      rw [show (10357 : ℕ) ^ 2 = 107267449 by decide]
      exact ModularSum107267449_6614_10357.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10357 21391 6614 74145763
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10657 + 6262 * 1 = 20743 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10657, modularPower (10657 ^ 2) i 6110) % 10657 ^ 2 = 88517042 := by
      rw [show (10657 : ℕ) ^ 2 = 113571649 by decide]
      exact ModularSum113571649_6110_10657.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10657 20743 6110 88517042
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10663 + 6262 * 1 = 20147 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10663, modularPower (10663 ^ 2) i 6550) % 10663 ^ 2 = 36989947 := by
      rw [show (10663 : ℕ) ^ 2 = 113699569 by decide]
      exact ModularSum113699569_6550_10663.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10663 20147 6550 36989947
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10939 + 6262 * 1 = 19661 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10939, modularPower (10939 ^ 2) i 7774) % 10939 ^ 2 = 108897745 := by
      rw [show (10939 : ℕ) ^ 2 = 119661721 by decide]
      exact ModularSum119661721_7774_10939.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10939 19661 7774 108897745
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11117 + 6262 * 1 = 19429 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11117, modularPower (11117 ^ 2) i 8088) % 11117 ^ 2 = 101387040 := by
      rw [show (11117 : ℕ) ^ 2 = 123587689 by decide]
      exact ModularSum123587689_8088_11117.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11117 19429 8088 101387040
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11701 + 6262 * 1 = 18257 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11701, modularPower (11701 ^ 2) i 11188) % 11701 ^ 2 = 1041389 := by
      rw [show (11701 : ℕ) ^ 2 = 136913401 by decide]
      exact ModularSum136913401_11188_11701.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11701 18257 11188 1041389
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12041 + 6262 * 1 = 18481 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12041, modularPower (12041 ^ 2) i 5980) % 12041 ^ 2 = 1324510 := by
      rw [show (12041 : ℕ) ^ 2 = 144985681 by decide]
      exact ModularSum144985681_5980_12041.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12041 18481 5980 1324510
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12197 + 6262 * 1 = 17761 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12197, modularPower (12197 ^ 2) i 9620) % 12197 ^ 2 = 50129670 := by
      rw [show (12197 : ℕ) ^ 2 = 148766809 by decide]
      exact ModularSum148766809_9620_12197.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12197 17761 9620 50129670
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12241 + 6262 * 1 = 17491 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12241, modularPower (12241 ^ 2) i 10370) % 12241 ^ 2 = 117183093 := by
      rw [show (12241 : ℕ) ^ 2 = 149842081 by decide]
      exact ModularSum149842081_10370_12241.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12241 17491 10370 117183093
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12979 + 6262 * 1 = 17183 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12979, modularPower (12979 ^ 2) i 3550) % 12979 ^ 2 = 151192371 := by
      rw [show (12979 : ℕ) ^ 2 = 168454441 by decide]
      exact ModularSum168454441_3550_12979.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12979 17183 3550 151192371
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 13309 + 6262 * 1 = 16421 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13309, modularPower (13309 ^ 2) i 496) % 13309 ^ 2 = 86694826 := by
      rw [show (13309 : ℕ) ^ 2 = 177129481 by decide]
      exact ModularSum177129481_496_13309.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13309 16421 496 86694826
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 13337 + 6262 * 1 = 16333 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13337, modularPower (13337 ^ 2) i 6456) % 13337 ^ 2 = 146520282 := by
      rw [show (13337 : ℕ) ^ 2 = 177875569 by decide]
      exact ModularSum177875569_6456_13337.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13337 16333 6456 146520282
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 13963 + 6262 * 0 = 15629 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13963, modularPower (13963 ^ 2) i 10804) % 13963 ^ 2 = 109791069 := by
      rw [show (13963 : ℕ) ^ 2 = 194965369 by decide]
      exact ModularSum194965369_10804_13963.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13963 15629 10804 109791069
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 14423 + 6262 * 0 = 15233 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14423, modularPower (14423 ^ 2) i 2746) % 14423 ^ 2 = 65711188 := by
      rw [show (14423 : ℕ) ^ 2 = 208022929 by decide]
      exact ModularSum208022929_2746_14423.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14423 15233 2746 65711188
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_223969981 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    223969981 ≤ q * r := by
  have hqlo : 9601 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9601 272543587 3454 3 213625157 223969981 primePairCandidates272543587
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage272543587 quartic_zero_three_prime_product_ge_213625157 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_223969981 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 223969981)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 223969981 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 223969981 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_223969981 hz

end OMA.A284760

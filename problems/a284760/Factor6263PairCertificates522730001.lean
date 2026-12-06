import Factor6263PairCertificates519836957
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [519836957, 522730001) with
-- screen_6263_prime_pairs.py 11003 522730001 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum138839089_2720_11783
import ModularSum156025081_6488_12491
import ModularSum187169761_11608_13681
import ModularSum203091001_10708_14251
import ModularSum214710409_13828_14653
import ModularSum331640521_16604_18211
import ModularSum335952241_1950_18329

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 519836957 522730001 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 519836957 522730001 primePairCandidates672272297 =
      [(11783, 5), (12491, 4), (13681, 4), (14251, 4), (14653, 3), (18211, 2), (18329, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 11783 + 6262 * 5 = 44269 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11783, modularPower (11783 ^ 2) i 2720) % 11783 ^ 2 = 94157953 := by
      rw [show (11783 : ℕ) ^ 2 = 138839089 by decide]
      exact ModularSum138839089_2720_11783.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11783 44269 2720 94157953
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12491 + 6262 * 4 = 41647 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12491, modularPower (12491 ^ 2) i 6488) % 12491 ^ 2 = 11341828 := by
      rw [show (12491 : ℕ) ^ 2 = 156025081 by decide]
      exact ModularSum156025081_6488_12491.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12491 41647 6488 11341828
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13681 + 6262 * 4 = 37997 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13681, modularPower (13681 ^ 2) i 11608) % 13681 ^ 2 = 74055253 := by
      rw [show (13681 : ℕ) ^ 2 = 187169761 by decide]
      exact ModularSum187169761_11608_13681.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13681 37997 11608 74055253
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14251 + 6262 * 4 = 36497 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14251, modularPower (14251 ^ 2) i 10708) % 14251 ^ 2 = 35413735 := by
      rw [show (14251 : ℕ) ^ 2 = 203091001 by decide]
      exact ModularSum203091001_10708_14251.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14251 36497 10708 35413735
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14653 + 6262 * 3 = 35597 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14653, modularPower (14653 ^ 2) i 13828) % 14653 ^ 2 = 46625846 := by
      rw [show (14653 : ℕ) ^ 2 = 214710409 by decide]
      exact ModularSum214710409_13828_14653.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14653 35597 13828 46625846
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18211 + 6262 * 2 = 28549 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18211, modularPower (18211 ^ 2) i 16604) % 18211 ^ 2 = 319293463 := by
      rw [show (18211 : ℕ) ^ 2 = 331640521 by decide]
      exact ModularSum331640521_16604_18211.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18211 28549 16604 319293463
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18329 + 6262 * 2 = 28439 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18329, modularPower (18329 ^ 2) i 1950) % 18329 ^ 2 = 262911176 := by
      rw [show (18329 : ℕ) ^ 2 = 335952241 by decide]
      exact ModularSum335952241_1950_18329.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18329 28439 1950 262911176
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_522730001 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    522730001 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 519836957 522730001 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_519836957 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_522730001 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 522730001)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 522730001 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 522730001 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_522730001 hz

end OMA.A284760

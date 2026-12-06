import Factor6263PairCertificates511771501
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [511771501, 514119751) with
-- screen_6263_prime_pairs.py 11003 514119751 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum161366209_2516_12703
import ModularSum167780209_2106_12953
import ModularSum216060601_6152_14699
import ModularSum217651009_5368_14753
import ModularSum244265641_5112_15629
import ModularSum364084561_18680_19081

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 511771501 514119751 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 511771501 514119751 primePairCandidates672272297 =
      [(12703, 4), (12953, 4), (14699, 3), (14753, 3), (15629, 3), (19081, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 12703 + 6262 * 4 = 40459 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12703, modularPower (12703 ^ 2) i 2516) % 12703 ^ 2 = 159270214 := by
      rw [show (12703 : ℕ) ^ 2 = 161366209 by decide]
      exact ModularSum161366209_2516_12703.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12703 40459 2516 159270214
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12953 + 6262 * 4 = 39667 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12953, modularPower (12953 ^ 2) i 2106) % 12953 ^ 2 = 139555622 := by
      rw [show (12953 : ℕ) ^ 2 = 167780209 by decide]
      exact ModularSum167780209_2106_12953.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12953 39667 2106 139555622
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14699 + 6262 * 3 = 34919 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14699, modularPower (14699 ^ 2) i 6152) % 14699 ^ 2 = 68379748 := by
      rw [show (14699 : ℕ) ^ 2 = 216060601 by decide]
      exact ModularSum216060601_6152_14699.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14699 34919 6152 68379748
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14753 + 6262 * 3 = 34781 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14753, modularPower (14753 ^ 2) i 5368) % 14753 ^ 2 = 17895389 := by
      rw [show (14753 : ℕ) ^ 2 = 217651009 by decide]
      exact ModularSum217651009_5368_14753.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14753 34781 5368 17895389
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 15629 + 6262 * 3 = 32749 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15629, modularPower (15629 ^ 2) i 5112) % 15629 ^ 2 = 109903128 := by
      rw [show (15629 : ℕ) ^ 2 = 244265641 by decide]
      exact ModularSum244265641_5112_15629.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15629 32749 5112 109903128
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 19081 + 6262 * 2 = 26821 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19081, modularPower (19081 ^ 2) i 18680) % 19081 ^ 2 = 29289335 := by
      rw [show (19081 : ℕ) ^ 2 = 364084561 by decide]
      exact ModularSum364084561_18680_19081.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19081 26821 18680 29289335
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_514119751 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    514119751 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 511771501 514119751 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_511771501 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_514119751 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 514119751)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 514119751 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 514119751 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_514119751 hz

end OMA.A284760

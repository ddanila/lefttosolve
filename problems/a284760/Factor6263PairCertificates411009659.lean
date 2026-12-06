import Factor6263PairCertificates406250539
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [406250539, 411009659) with
-- screen_6263_prime_pairs.py 10427 411009659 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum117961321_8978_10861
import ModularSum127080529_710_11273
import ModularSum153536881_9044_12391
import ModularSum157577809_7694_12553
import ModularSum164583241_3340_12829
import ModularSum165199609_398_12853
import ModularSum179854921_5396_13411
import ModularSum232044289_13730_15233
import ModularSum322525681_4658_17959
import ModularSum334414369_10010_18287
import ModularSum370524001_17714_19249
import ModularSum381459961_5084_19531

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 406250539 411009659 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 406250539 411009659 primePairCandidates500485573 =
      [(10861, 4), (11273, 4), (12391, 3), (12553, 3), (12829, 3), (12853, 3), (13411, 3), (15233,
       2), (17959, 1), (18287, 1), (19249, 1), (19531, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10861 + 6262 * 4 = 37747 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10861, modularPower (10861 ^ 2) i 8978) % 10861 ^ 2 = 8982047 := by
      rw [show (10861 : ℕ) ^ 2 = 117961321 by decide]
      exact ModularSum117961321_8978_10861.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10861 37747 8978 8982047
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11273 + 6262 * 4 = 36343 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11273, modularPower (11273 ^ 2) i 710) % 11273 ^ 2 = 22433270 := by
      rw [show (11273 : ℕ) ^ 2 = 127080529 by decide]
      exact ModularSum127080529_710_11273.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11273 36343 710 22433270
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12391 + 6262 * 3 = 32839 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12391, modularPower (12391 ^ 2) i 9044) % 12391 ^ 2 = 44520863 := by
      rw [show (12391 : ℕ) ^ 2 = 153536881 by decide]
      exact ModularSum153536881_9044_12391.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12391 32839 9044 44520863
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12553 + 6262 * 3 = 32719 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12553, modularPower (12553 ^ 2) i 7694) % 12553 ^ 2 = 32612694 := by
      rw [show (12553 : ℕ) ^ 2 = 157577809 by decide]
      exact ModularSum157577809_7694_12553.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12553 32719 7694 32612694
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12829 + 6262 * 3 = 31793 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12829, modularPower (12829 ^ 2) i 3340) % 12829 ^ 2 = 33535006 := by
      rw [show (12829 : ℕ) ^ 2 = 164583241 by decide]
      exact ModularSum164583241_3340_12829.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12829 31793 3340 33535006
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12853 + 6262 * 3 = 31891 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12853, modularPower (12853 ^ 2) i 398) % 12853 ^ 2 = 26271532 := by
      rw [show (12853 : ℕ) ^ 2 = 165199609 by decide]
      exact ModularSum165199609_398_12853.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12853 31891 398 26271532
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13411 + 6262 * 3 = 30403 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13411, modularPower (13411 ^ 2) i 5396) % 13411 ^ 2 = 71534274 := by
      rw [show (13411 : ℕ) ^ 2 = 179854921 by decide]
      exact ModularSum179854921_5396_13411.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13411 30403 5396 71534274
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15233 + 6262 * 2 = 26947 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15233, modularPower (15233 ^ 2) i 13730) % 15233 ^ 2 = 174448316 := by
      rw [show (15233 : ℕ) ^ 2 = 232044289 by decide]
      exact ModularSum232044289_13730_15233.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15233 26947 13730 174448316
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17959 + 6262 * 1 = 22621 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17959, modularPower (17959 ^ 2) i 4658) % 17959 ^ 2 = 55116171 := by
      rw [show (17959 : ℕ) ^ 2 = 322525681 by decide]
      exact ModularSum322525681_4658_17959.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17959 22621 4658 55116171
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18287 + 6262 * 1 = 22381 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18287, modularPower (18287 ^ 2) i 10010) % 18287 ^ 2 = 170544562 := by
      rw [show (18287 : ℕ) ^ 2 = 334414369 by decide]
      exact ModularSum334414369_10010_18287.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18287 22381 10010 170544562
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 19249 + 6262 * 1 = 21187 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19249, modularPower (19249 ^ 2) i 17714) % 19249 ^ 2 = 216936230 := by
      rw [show (19249 : ℕ) ^ 2 = 370524001 by decide]
      exact ModularSum370524001_17714_19249.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19249 21187 17714 216936230
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 19531 + 6262 * 1 = 20959 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19531, modularPower (19531 ^ 2) i 5084) % 19531 ^ 2 = 331148105 := by
      rw [show (19531 : ℕ) ^ 2 = 381459961 by decide]
      exact ModularSum381459961_5084_19531.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19531 20959 5084 331148105
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_411009659 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    411009659 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 406250539 411009659 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_406250539 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_411009659 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 411009659)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 411009659 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 411009659 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_411009659 hz

end OMA.A284760

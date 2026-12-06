import Factor6263PairCertificates246331583
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [246331583, 252305531) with
-- screen_6263_prime_pairs.py 9803 252305531 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum104919049_3494_10243
import ModularSum108847489_4142_10433
import ModularSum139546969_10308_11813
import ModularSum145178401_5656_12049
import ModularSum186841561_4096_13669
import ModularSum214710409_12670_14653
import ModularSum244640881_9410_15641

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 246331583 252305531 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 246331583 252305531 primePairCandidates341644353 =
      [(10243, 2), (10433, 2), (11813, 1), (12049, 1), (13669, 1), (14653, 1), (15641, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 10243 + 6262 * 2 = 24061 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10243, modularPower (10243 ^ 2) i 3494) % 10243 ^ 2 = 36014388 := by
      rw [show (10243 : ℕ) ^ 2 = 104919049 by decide]
      exact ModularSum104919049_3494_10243.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10243 24061 3494 36014388
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 10433 + 6262 * 2 = 24151 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10433, modularPower (10433 ^ 2) i 4142) % 10433 ^ 2 = 98383190 := by
      rw [show (10433 : ℕ) ^ 2 = 108847489 by decide]
      exact ModularSum108847489_4142_10433.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10433 24151 4142 98383190
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 11813 + 6262 * 1 = 21221 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11813, modularPower (11813 ^ 2) i 10308) % 11813 ^ 2 = 53453825 := by
      rw [show (11813 : ℕ) ^ 2 = 139546969 by decide]
      exact ModularSum139546969_10308_11813.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11813 21221 10308 53453825
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 12049 + 6262 * 1 = 20717 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12049, modularPower (12049 ^ 2) i 5656) % 12049 ^ 2 = 58461748 := by
      rw [show (12049 : ℕ) ^ 2 = 145178401 by decide]
      exact ModularSum145178401_5656_12049.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12049 20717 5656 58461748
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13669 + 6262 * 1 = 18149 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13669, modularPower (13669 ^ 2) i 4096) % 13669 ^ 2 = 149142459 := by
      rw [show (13669 : ℕ) ^ 2 = 186841561 by decide]
      exact ModularSum186841561_4096_13669.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13669 18149 4096 149142459
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14653 + 6262 * 1 = 16811 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14653, modularPower (14653 ^ 2) i 12670) % 14653 ^ 2 = 149240805 := by
      rw [show (14653 : ℕ) ^ 2 = 214710409 by decide]
      exact ModularSum214710409_12670_14653.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14653 16811 12670 149240805
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 15641 + 6262 * 1 = 16091 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15641, modularPower (15641 ^ 2) i 9410) % 15641 ^ 2 = 184329185 := by
      rw [show (15641 : ℕ) ^ 2 = 244640881 by decide]
      exact ModularSum244640881_9410_15641.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15641 16091 9410 184329185
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_252305531 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    252305531 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 246331583 252305531 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_246331583 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_252305531 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 252305531)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 252305531 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 252305531 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_252305531 hz

end OMA.A284760

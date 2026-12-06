import Factor6263PairCertificates415512037
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [415512037, 416169547) with
-- screen_6263_prime_pairs.py 10831 416169547 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum146434201_11428_12101
import ModularSum152349649_6794_12343
import ModularSum252079129_10972_15877
import ModularSum277255801_74_16651
import ModularSum300710281_650_17341

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 415512037 416169547 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 415512037 416169547 primePairCandidates592076615 =
      [(12101, 3), (12343, 3), (15877, 2), (16651, 2), (17341, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 12101 + 6262 * 3 = 34337 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12101, modularPower (12101 ^ 2) i 11428) % 12101 ^ 2 = 101817814 := by
      rw [show (12101 : ℕ) ^ 2 = 146434201 by decide]
      exact ModularSum146434201_11428_12101.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12101 34337 11428 101817814
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12343 + 6262 * 3 = 33679 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12343, modularPower (12343 ^ 2) i 6794) % 12343 ^ 2 = 67195292 := by
      rw [show (12343 : ℕ) ^ 2 = 152349649 by decide]
      exact ModularSum152349649_6794_12343.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12343 33679 6794 67195292
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15877 + 6262 * 2 = 26177 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15877, modularPower (15877 ^ 2) i 10972) % 15877 ^ 2 = 85148351 := by
      rw [show (15877 : ℕ) ^ 2 = 252079129 by decide]
      exact ModularSum252079129_10972_15877.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15877 26177 10972 85148351
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16651 + 6262 * 2 = 24979 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16651, modularPower (16651 ^ 2) i 74) % 16651 ^ 2 = 260804613 := by
      rw [show (16651 : ℕ) ^ 2 = 277255801 by decide]
      exact ModularSum277255801_74_16651.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16651 24979 74 260804613
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17341 + 6262 * 2 = 23971 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17341, modularPower (17341 ^ 2) i 650) % 17341 ^ 2 = 17063544 := by
      rw [show (17341 : ℕ) ^ 2 = 300710281 by decide]
      exact ModularSum300710281_650_17341.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17341 23971 650 17063544
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_416169547 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    416169547 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 415512037 416169547 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_415512037 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_416169547 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 416169547)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 416169547 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 416169547 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_416169547 hz

end OMA.A284760

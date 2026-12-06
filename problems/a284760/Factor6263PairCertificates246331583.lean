import Factor6263PairCertificates241033931
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [241033931, 246331583) with
-- screen_6263_prime_pairs.py 9803 246331583 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum150381169_308_12263
import ModularSum155725441_4560_12479
import ModularSum164429329_6826_12823
import ModularSum169026001_7360_13001
import ModularSum208773601_8822_14449
import ModularSum236882881_13276_15391

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 241033931 246331583 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 241033931 246331583 primePairCandidates341644353 =
      [(12263, 1), (12479, 1), (12823, 1), (13001, 1), (14449, 1), (15391, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 12263 + 6262 * 1 = 20021 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12263, modularPower (12263 ^ 2) i 308) % 12263 ^ 2 = 136082511 := by
      rw [show (12263 : ℕ) ^ 2 = 150381169 by decide]
      exact ModularSum150381169_308_12263.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12263 20021 308 136082511
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 12479 + 6262 * 1 = 19687 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12479, modularPower (12479 ^ 2) i 4560) % 12479 ^ 2 = 80202533 := by
      rw [show (12479 : ℕ) ^ 2 = 155725441 by decide]
      exact ModularSum155725441_4560_12479.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12479 19687 4560 80202533
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 12823 + 6262 * 1 = 18797 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12823, modularPower (12823 ^ 2) i 6826) % 12823 ^ 2 = 58780632 := by
      rw [show (12823 : ℕ) ^ 2 = 164429329 by decide]
      exact ModularSum164429329_6826_12823.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12823 18797 6826 58780632
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13001 + 6262 * 1 = 18701 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13001, modularPower (13001 ^ 2) i 7360) % 13001 ^ 2 = 106270174 := by
      rw [show (13001 : ℕ) ^ 2 = 169026001 by decide]
      exact ModularSum169026001_7360_13001.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13001 18701 7360 106270174
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14449 + 6262 * 1 = 16927 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14449, modularPower (14449 ^ 2) i 8822) % 14449 ^ 2 = 96923892 := by
      rw [show (14449 : ℕ) ^ 2 = 208773601 by decide]
      exact ModularSum208773601_8822_14449.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14449 16927 8822 96923892
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 15391 + 6262 * 0 = 15773 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15391, modularPower (15391 ^ 2) i 13276) % 15391 ^ 2 = 80787359 := by
      rw [show (15391 : ℕ) ^ 2 = 236882881 by decide]
      exact ModularSum236882881_13276_15391.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15391 15773 13276 80787359
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_246331583 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    246331583 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 241033931 246331583 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_241033931 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_246331583 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 246331583)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 246331583 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 246331583 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_246331583 hz

end OMA.A284760

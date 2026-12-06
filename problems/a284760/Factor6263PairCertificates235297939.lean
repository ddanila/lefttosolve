import Factor6263PairCertificates234058063
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [234058063, 235297939) with
-- screen_6263_prime_pairs.py 9803 235297939 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum114297481_5916_10691
import ModularSum133379401_288_11549
import ModularSum180660481_3628_13441
import ModularSum231557089_11230_15217

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 234058063 235297939 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 234058063 235297939 primePairCandidates341644353 =
      [(10691, 1), (11549, 1), (13441, 1), (15217, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 10691 + 6262 * 1 = 21893 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10691, modularPower (10691 ^ 2) i 5916) % 10691 ^ 2 = 63964253 := by
      rw [show (10691 : ℕ) ^ 2 = 114297481 by decide]
      exact ModularSum114297481_5916_10691.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10691 21893 5916 63964253
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 11549 + 6262 * 1 = 20369 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11549, modularPower (11549 ^ 2) i 288) % 11549 ^ 2 = 131300581 := by
      rw [show (11549 : ℕ) ^ 2 = 133379401 by decide]
      exact ModularSum133379401_288_11549.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11549 20369 288 131300581
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13441 + 6262 * 1 = 17417 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13441, modularPower (13441 ^ 2) i 3628) % 13441 ^ 2 = 141036413 := by
      rw [show (13441 : ℕ) ^ 2 = 180660481 by decide]
      exact ModularSum180660481_3628_13441.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13441 17417 3628 141036413
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 15217 + 6262 * 0 = 15383 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15217, modularPower (15217 ^ 2) i 11230) % 15217 ^ 2 = 183577888 := by
      rw [show (15217 : ℕ) ^ 2 = 231557089 by decide]
      exact ModularSum231557089_11230_15217.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15217 15383 11230 183577888
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_235297939 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    235297939 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 234058063 235297939 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_234058063 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_235297939 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 235297939)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 235297939 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 235297939 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_235297939 hz

end OMA.A284760

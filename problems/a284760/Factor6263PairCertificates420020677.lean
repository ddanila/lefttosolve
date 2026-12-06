import Factor6263PairCertificates419557289
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [419557289, 420020677) with
-- screen_6263_prime_pairs.py 10831 420020677 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum122301481_4208_11059
import ModularSum340439401_17254_18451

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 419557289 420020677 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 419557289 420020677 primePairCandidates592076615 =
      [(11059, 4), (18451, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 11059 + 6262 * 4 = 37963 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11059, modularPower (11059 ^ 2) i 4208) % 11059 ^ 2 = 89511546 := by
      rw [show (11059 : ℕ) ^ 2 = 122301481 by decide]
      exact ModularSum122301481_4208_11059.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11059 37963 4208 89511546
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18451 + 6262 * 1 = 22739 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18451, modularPower (18451 ^ 2) i 17254) % 18451 ^ 2 = 281285495 := by
      rw [show (18451 : ℕ) ^ 2 = 340439401 by decide]
      exact ModularSum340439401_17254_18451.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18451 22739 17254 281285495
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_420020677 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    420020677 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 419557289 420020677 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_419557289 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_420020677 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 420020677)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 420020677 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 420020677 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_420020677 hz

end OMA.A284760

import Factor6263PairCertificates320022799
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [320022799, 321375391) with
-- screen_6263_prime_pairs.py 10427 321375391 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum248598289_14616_15767
import ModularSum268337161_668_16381
import ModularSum283282561_15604_16831

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 320022799 321375391 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 320022799 321375391 primePairCandidates500485573 =
      [(15767, 1), (16381, 1), (16831, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 15767 + 6262 * 1 = 20297 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15767, modularPower (15767 ^ 2) i 14616) % 15767 ^ 2 = 81152749 := by
      rw [show (15767 : ℕ) ^ 2 = 248598289 by decide]
      exact ModularSum248598289_14616_15767.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15767 20297 14616 81152749
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16381 + 6262 * 1 = 19597 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16381, modularPower (16381 ^ 2) i 668) % 16381 ^ 2 = 220733975 := by
      rw [show (16381 : ℕ) ^ 2 = 268337161 by decide]
      exact ModularSum268337161_668_16381.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16381 19597 668 220733975
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16831 + 6262 * 1 = 19079 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16831, modularPower (16831 ^ 2) i 15604) % 16831 ^ 2 = 260661697 := by
      rw [show (16831 : ℕ) ^ 2 = 283282561 by decide]
      exact ModularSum283282561_15604_16831.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16831 19079 15604 260661697
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_321375391 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    321375391 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 320022799 321375391 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_320022799 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_321375391 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 321375391)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 321375391 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 321375391 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_321375391 hz

end OMA.A284760

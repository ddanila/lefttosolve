import Factor6263PairCertificates259569451
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [259569451, 262825691) with
-- screen_6263_prime_pairs.py 9803 262825691 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum98823481_310_9941
import ModularSum120055849_9518_10957
import ModularSum208715809_1302_14447
import ModularSum227195329_14650_15073

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 259569451 262825691 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 259569451 262825691 primePairCandidates341644353 =
      [(9941, 2), (10957, 2), (14447, 1), (15073, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 9941 + 6262 * 2 = 26111 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9941, modularPower (9941 ^ 2) i 310) % 9941 ^ 2 = 18818313 := by
      rw [show (9941 : ℕ) ^ 2 = 98823481 by decide]
      exact ModularSum98823481_310_9941.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9941 26111 310 18818313
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 10957 + 6262 * 2 = 23899 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10957, modularPower (10957 ^ 2) i 9518) % 10957 ^ 2 = 32871 := by
      rw [show (10957 : ℕ) ^ 2 = 120055849 by decide]
      exact ModularSum120055849_9518_10957.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10957 23899 9518 32871
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14447 + 6262 * 1 = 18169 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14447, modularPower (14447 ^ 2) i 1302) % 14447 ^ 2 = 8003638 := by
      rw [show (14447 : ℕ) ^ 2 = 208715809 by decide]
      exact ModularSum208715809_1302_14447.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14447 18169 1302 8003638
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 15073 + 6262 * 1 = 17387 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15073, modularPower (15073 ^ 2) i 14650) % 15073 ^ 2 = 37923668 := by
      rw [show (15073 : ℕ) ^ 2 = 227195329 by decide]
      exact ModularSum227195329_14650_15073.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15073 17387 14650 37923668
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_262825691 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    262825691 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 259569451 262825691 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_259569451 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_262825691 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 262825691)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 262825691 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 262825691 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_262825691 hz

end OMA.A284760

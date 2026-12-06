import Factor6263PairCertificates323635973
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [323635973, 324794443) with
-- screen_6263_prime_pairs.py 10427 324794443 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum123054649_3538_11093
import ModularSum305935081_13036_17491
import ModularSum312617761_2720_17681

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 323635973 324794443 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 323635973 324794443 primePairCandidates500485573 =
      [(11093, 3), (17491, 1), (17681, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 11093 + 6262 * 3 = 29251 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11093, modularPower (11093 ^ 2) i 3538) % 11093 ^ 2 = 30228425 := by
      rw [show (11093 : ℕ) ^ 2 = 123054649 by decide]
      exact ModularSum123054649_3538_11093.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11093 29251 3538 30228425
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17491 + 6262 * 1 = 18503 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17491, modularPower (17491 ^ 2) i 13036) % 17491 ^ 2 = 83449561 := by
      rw [show (17491 : ℕ) ^ 2 = 305935081 by decide]
      exact ModularSum305935081_13036_17491.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17491 18503 13036 83449561
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17681 + 6262 * 1 = 18341 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17681, modularPower (17681 ^ 2) i 2720) % 17681 ^ 2 = 32780574 := by
      rw [show (17681 : ℕ) ^ 2 = 312617761 by decide]
      exact ModularSum312617761_2720_17681.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17681 18341 2720 32780574
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_324794443 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    324794443 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 323635973 324794443 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_323635973 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_324794443 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 324794443)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 324794443 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 324794443 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_324794443 hz

end OMA.A284760

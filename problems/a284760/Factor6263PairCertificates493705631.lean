import Factor6263PairCertificates490380509
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [490380509, 493705631) with
-- screen_6263_prime_pairs.py 10831 493705631 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum165199609_7852_12853
import ModularSum208022929_4788_14423
import ModularSum267289801_2530_16349
import ModularSum441714289_17146_21017

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 490380509 493705631 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 490380509 493705631 primePairCandidates592076615 =
      [(12853, 4), (14423, 3), (16349, 3), (21017, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 12853 + 6262 * 4 = 38153 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12853, modularPower (12853 ^ 2) i 7852) % 12853 ^ 2 = 106551370 := by
      rw [show (12853 : ℕ) ^ 2 = 165199609 by decide]
      exact ModularSum165199609_7852_12853.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12853 38153 7852 106551370
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14423 + 6262 * 3 = 34019 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14423, modularPower (14423 ^ 2) i 4788) % 14423 ^ 2 = 169354866 := by
      rw [show (14423 : ℕ) ^ 2 = 208022929 by decide]
      exact ModularSum208022929_4788_14423.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14423 34019 4788 169354866
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16349 + 6262 * 3 = 30047 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16349, modularPower (16349 ^ 2) i 2530) % 16349 ^ 2 = 30850563 := by
      rw [show (16349 : ℕ) ^ 2 = 267289801 by decide]
      exact ModularSum267289801_2530_16349.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16349 30047 2530 30850563
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 21017 + 6262 * 2 = 23371 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21017, modularPower (21017 ^ 2) i 17146) % 21017 ^ 2 = 279189828 := by
      rw [show (21017 : ℕ) ^ 2 = 441714289 by decide]
      exact ModularSum441714289_17146_21017.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21017 23371 17146 279189828
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_493705631 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    493705631 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 490380509 493705631 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_490380509 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_493705631 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 493705631)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 493705631 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 493705631 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_493705631 hz

end OMA.A284760

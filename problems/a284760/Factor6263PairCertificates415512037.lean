import Factor6263PairCertificates413182573
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [413182573, 415512037) with
-- screen_6263_prime_pairs.py 10831 415512037 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum153239641_12028_12379
import ModularSum219662041_1340_14821
import ModularSum269517889_5224_16417
import ModularSum318229921_6400_17839
import ModularSum371448529_15008_19273
import ModularSum410508121_2316_20261
import ModularSum413756281_17530_20341

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 413182573 415512037 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 413182573 415512037 primePairCandidates592076615 =
      [(12379, 3), (14821, 2), (16417, 2), (17839, 1), (19273, 1), (20261, 1), (20341, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 12379 + 6262 * 3 = 33533 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12379, modularPower (12379 ^ 2) i 12028) % 12379 ^ 2 = 106459400 := by
      rw [show (12379 : ℕ) ^ 2 = 153239641 by decide]
      exact ModularSum153239641_12028_12379.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12379 33533 12028 106459400
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14821 + 6262 * 2 = 27901 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14821, modularPower (14821 ^ 2) i 1340) % 14821 ^ 2 = 95002610 := by
      rw [show (14821 : ℕ) ^ 2 = 219662041 by decide]
      exact ModularSum219662041_1340_14821.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14821 27901 1340 95002610
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16417 + 6262 * 2 = 25229 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16417, modularPower (16417 ^ 2) i 5224) % 16417 ^ 2 = 144453183 := by
      rw [show (16417 : ℕ) ^ 2 = 269517889 by decide]
      exact ModularSum269517889_5224_16417.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16417 25229 5224 144453183
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17839 + 6262 * 1 = 23279 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17839, modularPower (17839 ^ 2) i 6400) % 17839 ^ 2 = 73568036 := by
      rw [show (17839 : ℕ) ^ 2 = 318229921 by decide]
      exact ModularSum318229921_6400_17839.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17839 23279 6400 73568036
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19273 + 6262 * 1 = 21493 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19273, modularPower (19273 ^ 2) i 15008) % 19273 ^ 2 = 236614621 := by
      rw [show (19273 : ℕ) ^ 2 = 371448529 by decide]
      exact ModularSum371448529_15008_19273.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19273 21493 15008 236614621
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20261 + 6262 * 1 = 20393 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20261, modularPower (20261 ^ 2) i 2316) % 20261 ^ 2 = 32741776 := by
      rw [show (20261 : ℕ) ^ 2 = 410508121 by decide]
      exact ModularSum410508121_2316_20261.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20261 20393 2316 32741776
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20341 + 6262 * 1 = 20411 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20341, modularPower (20341 ^ 2) i 17530) % 20341 ^ 2 = 59802540 := by
      rw [show (20341 : ℕ) ^ 2 = 413756281 by decide]
      exact ModularSum413756281_17530_20341.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20341 20411 17530 59802540
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_415512037 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    415512037 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 413182573 415512037 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_413182573 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_415512037 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 415512037)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 415512037 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 415512037 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_415512037 hz

end OMA.A284760

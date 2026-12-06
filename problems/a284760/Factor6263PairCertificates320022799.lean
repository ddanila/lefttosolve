import Factor6263PairCertificates313767061
import Factor6263PairScreen423970931
import PrimeBatch10200
-- Generate modular sums for products in [313767061, 320022799) with
-- screen_6263_prime_pairs.py 10211 320022799 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum109767529_5600_10477
import ModularSum123632161_3866_11119
import ModularSum139405249_6450_11807
import ModularSum207907561_11960_14419
import ModularSum280261081_16616_16741

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10211 313767061 320022799 primePairCandidates423970931) :
    let r := partnerAtLeast 10211 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10211 313767061 320022799 primePairCandidates423970931 =
      [(10477, 3), (11119, 2), (11807, 2), (14419, 1), (16741, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10211 10477 + 6262 * 3 = 30253 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10477, modularPower (10477 ^ 2) i 5600) % 10477 ^ 2 = 2231601 := by
      rw [show (10477 : ℕ) ^ 2 = 109767529 by decide]
      exact ModularSum109767529_5600_10477.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10477 30253 5600 2231601
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11119 + 6262 * 2 = 28219 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11119, modularPower (11119 ^ 2) i 3866) % 11119 ^ 2 = 113914155 := by
      rw [show (11119 : ℕ) ^ 2 = 123632161 by decide]
      exact ModularSum123632161_3866_11119.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11119 28219 3866 113914155
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11807 + 6262 * 2 = 26729 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11807, modularPower (11807 ^ 2) i 6450) % 11807 ^ 2 = 101906217 := by
      rw [show (11807 : ℕ) ^ 2 = 139405249 by decide]
      exact ModularSum139405249_6450_11807.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11807 26729 6450 101906217
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14419 + 6262 * 1 = 22003 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14419, modularPower (14419 ^ 2) i 11960) % 14419 ^ 2 = 136014427 := by
      rw [show (14419 : ℕ) ^ 2 = 207907561 by decide]
      exact ModularSum207907561_11960_14419.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14419 22003 11960 136014427
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 16741 + 6262 * 1 = 18913 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16741, modularPower (16741 ^ 2) i 16616) % 16741 ^ 2 = 175495903 := by
      rw [show (16741 : ℕ) ^ 2 = 280261081 by decide]
      exact ModularSum280261081_16616_16741.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16741 18913 16616 175495903
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_320022799 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    320022799 ≤ q * r := by
  have hqlo : 10211 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10211 423970931 5190 5 313767061 320022799 primePairCandidates423970931
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage423970931 quartic_zero_three_prime_product_ge_313767061 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_320022799 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 320022799)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 320022799 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 320022799 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_320022799 hz

end OMA.A284760

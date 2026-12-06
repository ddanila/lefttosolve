import Factor6263PairCertificates518290243
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [518290243, 518597081) with
-- screen_6263_prime_pairs.py 11003 518597081 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum151856329_9548_12323
import ModularSum463153441_19666_21521

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 518290243 518597081 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 518290243 518597081 primePairCandidates672272297 =
      [(12323, 4), (21521, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 12323 + 6262 * 4 = 42073 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12323, modularPower (12323 ^ 2) i 9548) % 12323 ^ 2 = 145288170 := by
      rw [show (12323 : ℕ) ^ 2 = 151856329 by decide]
      exact ModularSum151856329_9548_12323.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12323 42073 9548 145288170
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 21521 + 6262 * 2 = 24083 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21521, modularPower (21521 ^ 2) i 19666) % 21521 ^ 2 = 274930775 := by
      rw [show (21521 : ℕ) ^ 2 = 463153441 by decide]
      exact ModularSum463153441_19666_21521.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21521 24083 19666 274930775
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_518597081 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    518597081 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 518290243 518597081 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_518290243 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_518597081 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 518597081)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 518597081 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 518597081 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_518597081 hz

end OMA.A284760

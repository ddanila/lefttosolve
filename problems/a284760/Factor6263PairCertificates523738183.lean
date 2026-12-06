import Factor6263PairCertificates522730001
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [522730001, 523738183) with
-- screen_6263_prime_pairs.py 11003 523738183 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum238733401_10588_15451
import ModularSum405176641_9604_20129

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 522730001 523738183 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 522730001 523738183 primePairCandidates672272297 =
      [(15451, 3), (20129, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 15451 + 6262 * 3 = 33857 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15451, modularPower (15451 ^ 2) i 10588) % 15451 ^ 2 = 160520439 := by
      rw [show (15451 : ℕ) ^ 2 = 238733401 by decide]
      exact ModularSum238733401_10588_15451.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15451 33857 10588 160520439
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20129 + 6262 * 2 = 25969 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20129, modularPower (20129 ^ 2) i 9604) % 20129 ^ 2 = 294990495 := by
      rw [show (20129 : ℕ) ^ 2 = 405176641 by decide]
      exact ModularSum405176641_9604_20129.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20129 25969 9604 294990495
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_523738183 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    523738183 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 522730001 523738183 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_522730001 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_523738183 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 523738183)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 523738183 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 523738183 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_523738183 hz

end OMA.A284760

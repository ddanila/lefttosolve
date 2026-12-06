import Factor6263PairCertificates514119751
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [514119751, 514720903) with
-- screen_6263_prime_pairs.py 11003 514720903 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum156175009_11356_12497
import ModularSum194072761_6534_13931
import ModularSum501356881_16160_22391

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 514119751 514720903 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 514119751 514720903 primePairCandidates672272297 =
      [(12497, 4), (13931, 4), (22391, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 12497 + 6262 * 4 = 41161 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12497, modularPower (12497 ^ 2) i 11356) % 12497 ^ 2 = 27130987 := by
      rw [show (12497 : ℕ) ^ 2 = 156175009 by decide]
      exact ModularSum156175009_11356_12497.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12497 41161 11356 27130987
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13931 + 6262 * 4 = 36929 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13931, modularPower (13931 ^ 2) i 6534) % 13931 ^ 2 = 45108578 := by
      rw [show (13931 : ℕ) ^ 2 = 194072761 by decide]
      exact ModularSum194072761_6534_13931.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13931 36929 6534 45108578
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 22391 + 6262 * 1 = 22961 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 22391, modularPower (22391 ^ 2) i 16160) % 22391 ^ 2 = 445468945 := by
      rw [show (22391 : ℕ) ^ 2 = 501356881 by decide]
      exact ModularSum501356881_16160_22391.residue
    exact not_quartic_zero_three_primes_of_middle_sum 22391 22961 16160 445468945
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_514720903 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    514720903 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 514119751 514720903 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_514119751 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_514720903 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 514720903)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 514720903 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 514720903 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_514720903 hz

end OMA.A284760

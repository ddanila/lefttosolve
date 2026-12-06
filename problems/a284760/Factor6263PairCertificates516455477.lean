import Factor6263PairCertificates514720903
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [514720903, 516455477) with
-- screen_6263_prime_pairs.py 11003 516455477 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum126585001_4966_11251
import ModularSum136866601_6818_11699
import ModularSum149108521_7946_12211
import ModularSum157226521_10240_12539
import ModularSum278589481_3980_16691
import ModularSum422014849_11650_20543

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 514720903 516455477 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 514720903 516455477 primePairCandidates672272297 =
      [(11251, 5), (11699, 5), (12211, 4), (12539, 4), (16691, 3), (20543, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 11251 + 6262 * 5 = 45863 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11251, modularPower (11251 ^ 2) i 4966) % 11251 ^ 2 = 56986315 := by
      rw [show (11251 : ℕ) ^ 2 = 126585001 by decide]
      exact ModularSum126585001_4966_11251.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11251 45863 4966 56986315
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11699 + 6262 * 5 = 43997 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11699, modularPower (11699 ^ 2) i 6818) % 11699 ^ 2 = 19525631 := by
      rw [show (11699 : ℕ) ^ 2 = 136866601 by decide]
      exact ModularSum136866601_6818_11699.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11699 43997 6818 19525631
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12211 + 6262 * 4 = 42283 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12211, modularPower (12211 ^ 2) i 7946) % 12211 ^ 2 = 49759825 := by
      rw [show (12211 : ℕ) ^ 2 = 149108521 by decide]
      exact ModularSum149108521_7946_12211.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12211 42283 7946 49759825
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12539 + 6262 * 4 = 41131 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12539, modularPower (12539 ^ 2) i 10240) % 12539 ^ 2 = 84425087 := by
      rw [show (12539 : ℕ) ^ 2 = 157226521 by decide]
      exact ModularSum157226521_10240_12539.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12539 41131 10240 84425087
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16691 + 6262 * 3 = 30881 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16691, modularPower (16691 ^ 2) i 3980) % 16691 ^ 2 = 11166279 := by
      rw [show (16691 : ℕ) ^ 2 = 278589481 by decide]
      exact ModularSum278589481_3980_16691.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16691 30881 3980 11166279
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20543 + 6262 * 2 = 25057 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20543, modularPower (20543 ^ 2) i 11650) % 20543 ^ 2 = 63703843 := by
      rw [show (20543 : ℕ) ^ 2 = 422014849 by decide]
      exact ModularSum422014849_11650_20543.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20543 25057 11650 63703843
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_516455477 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    516455477 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 514720903 516455477 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_514720903 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_516455477 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 516455477)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 516455477 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 516455477 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_516455477 hz

end OMA.A284760

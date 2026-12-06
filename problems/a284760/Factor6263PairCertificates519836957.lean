import Factor6263PairCertificates518597081
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [518597081, 519836957) with
-- screen_6263_prime_pairs.py 11003 519836957 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum150087001_4550_12251
import ModularSum169234081_9056_13009
import ModularSum213773641_7968_14621
import ModularSum286320241_3448_16921

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 518597081 519836957 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 518597081 519836957 primePairCandidates672272297 =
      [(12251, 5), (13009, 4), (14621, 3), (16921, 3)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 12251 + 6262 * 5 = 42331 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12251, modularPower (12251 ^ 2) i 4550) % 12251 ^ 2 = 61255 := by
      rw [show (12251 : ℕ) ^ 2 = 150087001 by decide]
      exact ModularSum150087001_4550_12251.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12251 42331 4550 61255
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13009 + 6262 * 4 = 39877 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13009, modularPower (13009 ^ 2) i 9056) % 13009 ^ 2 = 77247442 := by
      rw [show (13009 : ℕ) ^ 2 = 169234081 by decide]
      exact ModularSum169234081_9056_13009.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13009 39877 9056 77247442
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14621 + 6262 * 3 = 35537 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14621, modularPower (14621 ^ 2) i 7968) % 14621 ^ 2 = 170831764 := by
      rw [show (14621 : ℕ) ^ 2 = 213773641 by decide]
      exact ModularSum213773641_7968_14621.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14621 35537 7968 170831764
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16921 + 6262 * 3 = 30677 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16921, modularPower (16921 ^ 2) i 3448) % 16921 ^ 2 = 184658873 := by
      rw [show (16921 : ℕ) ^ 2 = 286320241 by decide]
      exact ModularSum286320241_3448_16921.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16921 30677 3448 184658873
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_519836957 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    519836957 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 518597081 519836957 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_518597081 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_519836957 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 519836957)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 519836957 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 519836957 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_519836957 hz

end OMA.A284760

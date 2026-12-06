import Factor6263PairCertificates231258949
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [231258949, 234058063) with
-- screen_6263_prime_pairs.py 9803 234058063 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum109390681_6812_10459
import ModularSum139736041_4006_11821
import ModularSum172160641_9448_13121
import ModularSum182223001_1350_13499
import ModularSum214827649_694_14657

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 231258949 234058063 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 231258949 234058063 primePairCandidates341644353 =
      [(10459, 1), (11821, 1), (13121, 1), (13499, 1), (14657, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 10459 + 6262 * 1 = 22111 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10459, modularPower (10459 ^ 2) i 6812) % 10459 ^ 2 = 66519240 := by
      rw [show (10459 : ℕ) ^ 2 = 109390681 by decide]
      exact ModularSum109390681_6812_10459.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10459 22111 6812 66519240
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 11821 + 6262 * 1 = 19583 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11821, modularPower (11821 ^ 2) i 4006) % 11821 ^ 2 = 58596697 := by
      rw [show (11821 : ℕ) ^ 2 = 139736041 by decide]
      exact ModularSum139736041_4006_11821.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11821 19583 4006 58596697
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13121 + 6262 * 1 = 17837 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13121, modularPower (13121 ^ 2) i 9448) % 13121 ^ 2 = 119860335 := by
      rw [show (13121 : ℕ) ^ 2 = 172160641 by decide]
      exact ModularSum172160641_9448_13121.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13121 17837 9448 119860335
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13499 + 6262 * 1 = 17203 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13499, modularPower (13499 ^ 2) i 1350) % 13499 ^ 2 = 22556829 := by
      rw [show (13499 : ℕ) ^ 2 = 182223001 by decide]
      exact ModularSum182223001_1350_13499.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13499 17203 1350 22556829
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14657 + 6262 * 0 = 15887 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14657, modularPower (14657 ^ 2) i 694) % 14657 ^ 2 = 140648572 := by
      rw [show (14657 : ℕ) ^ 2 = 214827649 by decide]
      exact ModularSum214827649_694_14657.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14657 15887 694 140648572
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_234058063 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    234058063 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 231258949 234058063 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_231258949 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_234058063 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 234058063)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 234058063 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 234058063 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_234058063 hz

end OMA.A284760

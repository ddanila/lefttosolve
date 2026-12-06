import Factor6263PairCertificates226712737
import Factor6263PairScreen272543587
import PrimeBatch9600
-- Generate modular sums for products in [226712737, 231258949) with
-- screen_6263_prime_pairs.py 9601 231258949 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum117440569_3082_10837
import ModularSum117657409_2412_10847
import ModularSum159087769_12140_12613
import ModularSum161010721_9810_12689
import ModularSum189090001_9328_13751
import ModularSum219662041_5788_14821

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9601 226712737 231258949 primePairCandidates272543587) :
    let r := partnerAtLeast 9601 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9601 226712737 231258949 primePairCandidates272543587 =
      [(10837, 1), (10847, 1), (12613, 1), (12689, 1), (13751, 1), (14821, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9601 10837 + 6262 * 1 = 21323 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10837, modularPower (10837 ^ 2) i 3082) % 10837 ^ 2 = 72802966 := by
      rw [show (10837 : ℕ) ^ 2 = 117440569 by decide]
      exact ModularSum117440569_3082_10837.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10837 21323 3082 72802966
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10847 + 6262 * 1 = 21017 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10847, modularPower (10847 ^ 2) i 2412) % 10847 ^ 2 = 10239568 := by
      rw [show (10847 : ℕ) ^ 2 = 117657409 by decide]
      exact ModularSum117657409_2412_10847.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10847 21017 2412 10239568
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12613 + 6262 * 1 = 18049 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12613, modularPower (12613 ^ 2) i 12140) % 12613 ^ 2 = 122951524 := by
      rw [show (12613 : ℕ) ^ 2 = 159087769 by decide]
      exact ModularSum159087769_12140_12613.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12613 18049 12140 122951524
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12689 + 6262 * 1 = 17971 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12689, modularPower (12689 ^ 2) i 9810) % 12689 ^ 2 = 42254370 := by
      rw [show (12689 : ℕ) ^ 2 = 161010721 by decide]
      exact ModularSum161010721_9810_12689.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12689 17971 9810 42254370
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 13751 + 6262 * 1 = 16487 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13751, modularPower (13751 ^ 2) i 9328) % 13751 ^ 2 = 131569568 := by
      rw [show (13751 : ℕ) ^ 2 = 189090001 by decide]
      exact ModularSum189090001_9328_13751.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13751 16487 9328 131569568
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 14821 + 6262 * 0 = 15377 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14821, modularPower (14821 ^ 2) i 5788) % 14821 ^ 2 = 42269492 := by
      rw [show (14821 : ℕ) ^ 2 = 219662041 by decide]
      exact ModularSum219662041_5788_14821.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14821 15377 5788 42269492
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_231258949 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    231258949 ≤ q * r := by
  have hqlo : 9601 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9601 272543587 3454 3 226712737 231258949 primePairCandidates272543587
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage272543587 quartic_zero_three_prime_product_ge_226712737 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_231258949 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 231258949)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 231258949 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 231258949 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_231258949 hz

end OMA.A284760

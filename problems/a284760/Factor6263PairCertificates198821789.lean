import Factor6263PairCertificates192810269
-- Generate modular sums for products in [192810269, 198821789) with
-- screen_6263_prime_pairs.py 9403 198821789 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum89851441_8230_9479
import ModularSum92179201_2066_9601
import ModularSum97752769_7440_9887
import ModularSum103042801_4660_10151
import ModularSum131033809_7032_11447
import ModularSum145709041_6868_12071
import ModularSum146870161_7090_12119
import ModularSum173475241_7684_13171
import ModularSum181629529_140_13477
import ModularSum184878409_3644_13597

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 192810269 198821789) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 192810269 198821789 =
      [(9479, 1), (9601, 1), (9887, 1), (10151, 1), (11447, 1), (12071, 1), (12119, 1), (13171, 0),
       (13477, 0), (13597, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9479 + 6262 * 1 = 20681 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9479, modularPower (9479 ^ 2) i 8230) % 9479 ^ 2 = 86628581 := by
      rw [show (9479 : ℕ) ^ 2 = 89851441 by decide]
      exact ModularSum89851441_8230_9479.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9479 20681 8230 86628581
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9601 + 6262 * 1 = 20563 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9601, modularPower (9601 ^ 2) i 2066) % 9601 ^ 2 = 85890546 := by
      rw [show (9601 : ℕ) ^ 2 = 92179201 by decide]
      exact ModularSum92179201_2066_9601.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9601 20563 2066 85890546
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9887 + 6262 * 1 = 19699 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9887, modularPower (9887 ^ 2) i 7440) % 9887 ^ 2 = 23906766 := by
      rw [show (9887 : ℕ) ^ 2 = 97752769 by decide]
      exact ModularSum97752769_7440_9887.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9887 19699 7440 23906766
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10151 + 6262 * 1 = 19001 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10151, modularPower (10151 ^ 2) i 4660) % 10151 ^ 2 = 28981105 := by
      rw [show (10151 : ℕ) ^ 2 = 103042801 by decide]
      exact ModularSum103042801_4660_10151.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10151 19001 4660 28981105
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11447 + 6262 * 1 = 17341 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11447, modularPower (11447 ^ 2) i 7032) % 11447 ^ 2 = 8711167 := by
      rw [show (11447 : ℕ) ^ 2 = 131033809 by decide]
      exact ModularSum131033809_7032_11447.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11447 17341 7032 8711167
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12071 + 6262 * 1 = 16097 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12071, modularPower (12071 ^ 2) i 6868) % 12071 ^ 2 = 124403726 := by
      rw [show (12071 : ℕ) ^ 2 = 145709041 by decide]
      exact ModularSum145709041_6868_12071.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12071 16097 6868 124403726
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12119 + 6262 * 1 = 16103 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12119, modularPower (12119 ^ 2) i 7090) % 12119 ^ 2 = 44537325 := by
      rw [show (12119 : ℕ) ^ 2 = 146870161 by decide]
      exact ModularSum146870161_7090_12119.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12119 16103 7090 44537325
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 13171 + 6262 * 0 = 14639 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13171, modularPower (13171 ^ 2) i 7684) % 13171 ^ 2 = 79829431 := by
      rw [show (13171 : ℕ) ^ 2 = 173475241 by decide]
      exact ModularSum173475241_7684_13171.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13171 14639 7684 79829431
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 13477 + 6262 * 0 = 14341 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13477, modularPower (13477 ^ 2) i 140) % 13477 ^ 2 = 117492486 := by
      rw [show (13477 : ℕ) ^ 2 = 181629529 by decide]
      exact ModularSum181629529_140_13477.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13477 14341 140 117492486
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 13597 + 6262 * 0 = 14593 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13597, modularPower (13597 ^ 2) i 3644) % 13597 ^ 2 = 48364529 := by
      rw [show (13597 : ℕ) ^ 2 = 184878409 by decide]
      exact ModularSum184878409_3644_13597.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13597 14593 3644 48364529
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_198821789 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    198821789 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 192810269 198821789 (by decide)
    quartic_zero_three_prime_product_ge_192810269 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_198821789 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 198821789)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 198821789 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 198821789 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_198821789 hz

end OMA.A284760

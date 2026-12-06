import Factor6263PairScreen206179581
-- Generate each modular sum from the rows printed by
-- screen_6263_prime_pairs.py 9403 206179581 for products in [142324395, 154862549).
-- Use generate_modular_sum.py with --block-size 1024 --blocks-per-module 4.
import ModularSum94731289_2428_9733
import ModularSum97436641_2344_9871
import ModularSum120538441_5496_10979
import ModularSum129800449_300_11393
import ModularSum90459121_470_9511
import ModularSum119661721_1598_10939
import ModularSum116618401_10610_10799
import ModularSum149499529_2134_12227
import ModularSum90649441_4266_9521
import ModularSum100741369_8332_10037
import ModularSum138839089_7798_11783
import ModularSum96609241_3904_9829
import ModularSum95863681_8658_9791
namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ) (hm : (q, j) ∈ primePairCandidatesBelow 154862549) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBelow 154862549 =
      [(9511, 0), (9521, 1), (9733, 0), (9791, 1), (9829, 0), (9871, 0), (10037, 0), (10799, 0),
       (10939, 0), (10979, 0), (11393, 0), (11783, 0), (12227, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9511 + 6262 * 0 = 15391 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9511, modularPower (9511 ^ 2) i 470) % 9511 ^ 2 = 28399846 := by
      rw [show (9511 : ℕ) ^ 2 = 90459121 by decide]
      exact ModularSum90459121_470_9511.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9511 15391 470 28399846
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9521 + 6262 * 1 = 15803 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9521, modularPower (9521 ^ 2) i 4266) % 9521 ^ 2 = 30524326 := by
      rw [show (9521 : ℕ) ^ 2 = 90649441 by decide]
      exact ModularSum90649441_4266_9521.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9521 15803 4266 30524326
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9733 + 6262 * 0 = 14753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9733, modularPower (9733 ^ 2) i 2428) % 9733 ^ 2 = 83295014 := by
      rw [show (9733 : ℕ) ^ 2 = 94731289 by decide]
      exact ModularSum94731289_2428_9733.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9733 14753 2428 83295014
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9791 + 6262 * 1 = 15797 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9791, modularPower (9791 ^ 2) i 8658) % 9791 ^ 2 = 72003014 := by
      rw [show (9791 : ℕ) ^ 2 = 95863681 by decide]
      exact ModularSum95863681_8658_9791.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9791 15797 8658 72003014
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9829 + 6262 * 0 = 15641 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9829, modularPower (9829 ^ 2) i 3904) % 9829 ^ 2 = 73540578 := by
      rw [show (9829 : ℕ) ^ 2 = 96609241 by decide]
      exact ModularSum96609241_3904_9829.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9829 15641 3904 73540578
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9871 + 6262 * 0 = 14699 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9871, modularPower (9871 ^ 2) i 2344) % 9871 ^ 2 = 69037774 := by
      rw [show (9871 : ℕ) ^ 2 = 97436641 by decide]
      exact ModularSum97436641_2344_9871.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9871 14699 2344 69037774
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10037 + 6262 * 0 = 15101 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10037, modularPower (10037 ^ 2) i 8332) % 10037 ^ 2 = 78348822 := by
      rw [show (10037 : ℕ) ^ 2 = 100741369 by decide]
      exact ModularSum100741369_8332_10037.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10037 15101 8332 78348822
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10799 + 6262 * 0 = 13691 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10799, modularPower (10799 ^ 2) i 10610) % 10799 ^ 2 = 82579953 := by
      rw [show (10799 : ℕ) ^ 2 = 116618401 by decide]
      exact ModularSum116618401_10610_10799.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10799 13691 10610 82579953
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10939 + 6262 * 0 = 13399 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10939, modularPower (10939 ^ 2) i 1598) % 10939 ^ 2 = 103723598 := by
      rw [show (10939 : ℕ) ^ 2 = 119661721 by decide]
      exact ModularSum119661721_1598_10939.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10939 13399 1598 103723598
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10979 + 6262 * 0 = 13219 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10979, modularPower (10979 ^ 2) i 5496) % 10979 ^ 2 = 51107245 := by
      rw [show (10979 : ℕ) ^ 2 = 120538441 by decide]
      exact ModularSum120538441_5496_10979.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10979 13219 5496 51107245
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11393 + 6262 * 0 = 12809 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11393, modularPower (11393 ^ 2) i 300) % 11393 ^ 2 = 51667255 := by
      rw [show (11393 : ℕ) ^ 2 = 129800449 by decide]
      exact ModularSum129800449_300_11393.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11393 12809 300 51667255
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11783 + 6262 * 0 = 12959 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11783, modularPower (11783 ^ 2) i 7798) % 11783 ^ 2 = 17580236 := by
      rw [show (11783 : ℕ) ^ 2 = 138839089 by decide]
      exact ModularSum138839089_7798_11783.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11783 12959 7798 17580236
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12227 + 6262 * 0 = 12281 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12227, modularPower (12227 ^ 2) i 2134) % 12227 ^ 2 = 105250016 := by
      rw [show (12227 : ℕ) ^ 2 = 149499529 by decide]
      exact ModularSum149499529_2134_12227.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12227 12281 2134 105250016
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_154862549 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    154862549 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_certificates 154862549 (by decide)
    candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- A composite quartic zero divisible by 6263 below the resulting
product cutoff has a prime cofactor in the surviving class. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_154862549 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 154862549)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 154862549 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 154862549 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_154862549 hz

end OMA.A284760

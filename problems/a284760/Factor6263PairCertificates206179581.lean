import Factor6263PairCertificates198821789
-- Generate modular sums for products in [198821789, 206179581) with
-- screen_6263_prime_pairs.py 9403 206179581 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum101223721_2226_10061
import ModularSum103205281_6742_10159
import ModularSum106729561_1958_10331
import ModularSum112381201_2586_10601
import ModularSum118439689_3986_10883
import ModularSum130484929_7664_11423
import ModularSum132043081_3860_11491
import ModularSum153784801_1240_12401
import ModularSum154678969_2796_12437
import ModularSum191573281_8336_13841

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 198821789 206179581) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 198821789 206179581 =
      [(10061, 1), (10159, 1), (10331, 1), (10601, 1), (10883, 1), (11423, 1), (11491, 1), (12401,
       1), (12437, 1), (13841, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 10061 + 6262 * 1 = 20183 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10061, modularPower (10061 ^ 2) i 2226) % 10061 ^ 2 = 90287414 := by
      rw [show (10061 : ℕ) ^ 2 = 101223721 by decide]
      exact ModularSum101223721_2226_10061.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10061 20183 2226 90287414
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10159 + 6262 * 1 = 19571 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10159, modularPower (10159 ^ 2) i 6742) % 10159 ^ 2 = 98135940 := by
      rw [show (10159 : ℕ) ^ 2 = 103205281 by decide]
      exact ModularSum103205281_6742_10159.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10159 19571 6742 98135940
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10331 + 6262 * 1 = 19387 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10331, modularPower (10331 ^ 2) i 1958) % 10331 ^ 2 = 61407464 := by
      rw [show (10331 : ℕ) ^ 2 = 106729561 by decide]
      exact ModularSum106729561_1958_10331.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10331 19387 1958 61407464
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10601 + 6262 * 1 = 19403 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10601, modularPower (10601 ^ 2) i 2586) % 10601 ^ 2 = 46050744 := by
      rw [show (10601 : ℕ) ^ 2 = 112381201 by decide]
      exact ModularSum112381201_2586_10601.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10601 19403 2586 46050744
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10883 + 6262 * 1 = 18307 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10883, modularPower (10883 ^ 2) i 3986) % 10883 ^ 2 = 113999425 := by
      rw [show (10883 : ℕ) ^ 2 = 118439689 by decide]
      exact ModularSum118439689_3986_10883.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10883 18307 3986 113999425
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11423 + 6262 * 1 = 17509 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11423, modularPower (11423 ^ 2) i 7664) % 11423 ^ 2 = 129171284 := by
      rw [show (11423 : ℕ) ^ 2 = 130484929 by decide]
      exact ModularSum130484929_7664_11423.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11423 17509 7664 129171284
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11491 + 6262 * 1 = 17431 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11491, modularPower (11491 ^ 2) i 3860) % 11491 ^ 2 = 116472776 := by
      rw [show (11491 : ℕ) ^ 2 = 132043081 by decide]
      exact ModularSum132043081_3860_11491.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11491 17431 3860 116472776
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12401 + 6262 * 1 = 16061 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12401, modularPower (12401 ^ 2) i 1240) % 12401 ^ 2 = 76489368 := by
      rw [show (12401 : ℕ) ^ 2 = 153784801 by decide]
      exact ModularSum153784801_1240_12401.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12401 16061 1240 76489368
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12437 + 6262 * 1 = 16229 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12437, modularPower (12437 ^ 2) i 2796) % 12437 ^ 2 = 37248815 := by
      rw [show (12437 : ℕ) ^ 2 = 154678969 by decide]
      exact ModularSum154678969_2796_12437.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12437 16229 2796 37248815
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 13841 + 6262 * 0 = 14533 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13841, modularPower (13841 ^ 2) i 8336) % 13841 ^ 2 = 169150861 := by
      rw [show (13841 : ℕ) ^ 2 = 191573281 by decide]
      exact ModularSum191573281_8336_13841.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13841 14533 8336 169150861
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_206179581 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    206179581 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 198821789 206179581 (by decide)
    quartic_zero_three_prime_product_ge_198821789 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_206179581 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 206179581)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 206179581 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 206179581 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_206179581 hz

end OMA.A284760

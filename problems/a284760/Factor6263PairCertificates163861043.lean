import Factor6263PairCertificates154862549
-- Generate modular sums for products in [154862549, 163861043) with
-- screen_6263_prime_pairs.py 9403 206179581 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum93334921_6076_9661
import ModularSum98148649_1924_9907
import ModularSum98624761_8686_9931
import ModularSum101828281_586_10091
import ModularSum110523169_6896_10513
import ModularSum117440569_10496_10837
import ModularSum119006281_4700_10909
import ModularSum126720049_6664_11257
import ModularSum133379401_9938_11549
import ModularSum134954689_9410_11617
import ModularSum141300769_5972_11887
import ModularSum143688169_11518_11987
namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 154862549 163861043) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 154862549 163861043 =
      [(9661, 1), (9907, 1), (9931, 1), (10091, 0), (10513, 0), (10837, 0), (10909, 0), (11257, 0),
       (11549, 0), (11617, 0), (11887, 0), (11987, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9661 + 6262 * 1 = 16193 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9661, modularPower (9661 ^ 2) i 6076) % 9661 ^ 2 = 75346139 := by
      rw [show (9661 : ℕ) ^ 2 = 93334921 by decide]
      exact ModularSum93334921_6076_9661.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9661 16193 6076 75346139
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9907 + 6262 * 1 = 16301 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9907, modularPower (9907 ^ 2) i 1924) % 9907 ^ 2 = 44799454 := by
      rw [show (9907 : ℕ) ^ 2 = 98148649 by decide]
      exact ModularSum98148649_1924_9907.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9907 16301 1924 44799454
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9931 + 6262 * 1 = 15923 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9931, modularPower (9931 ^ 2) i 8686) % 9931 ^ 2 = 1817373 := by
      rw [show (9931 : ℕ) ^ 2 = 98624761 by decide]
      exact ModularSum98624761_8686_9931.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9931 15923 8686 1817373
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10091 + 6262 * 0 = 15413 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10091, modularPower (10091 ^ 2) i 586) % 10091 ^ 2 = 32614112 := by
      rw [show (10091 : ℕ) ^ 2 = 101828281 by decide]
      exact ModularSum101828281_586_10091.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10091 15413 586 32614112
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10513 + 6262 * 0 = 15493 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10513, modularPower (10513 ^ 2) i 6896) % 10513 ^ 2 = 15790526 := by
      rw [show (10513 : ℕ) ^ 2 = 110523169 by decide]
      exact ModularSum110523169_6896_10513.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10513 15493 6896 15790526
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10837 + 6262 * 0 = 15061 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10837, modularPower (10837 ^ 2) i 10496) % 10837 ^ 2 = 97955643 := by
      rw [show (10837 : ℕ) ^ 2 = 117440569 by decide]
      exact ModularSum117440569_10496_10837.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10837 15061 10496 97955643
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10909 + 6262 * 0 = 14197 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10909, modularPower (10909 ^ 2) i 4700) % 10909 ^ 2 = 68933971 := by
      rw [show (10909 : ℕ) ^ 2 = 119006281 by decide]
      exact ModularSum119006281_4700_10909.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10909 14197 4700 68933971
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11257 + 6262 * 0 = 13757 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11257, modularPower (11257 ^ 2) i 6664) % 11257 ^ 2 = 22108748 := by
      rw [show (11257 : ℕ) ^ 2 = 126720049 by decide]
      exact ModularSum126720049_6664_11257.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11257 13757 6664 22108748
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11549 + 6262 * 0 = 14107 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11549, modularPower (11549 ^ 2) i 9938) % 11549 ^ 2 = 70599037 := by
      rw [show (11549 : ℕ) ^ 2 = 133379401 by decide]
      exact ModularSum133379401_9938_11549.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11549 14107 9938 70599037
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11617 + 6262 * 0 = 13411 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11617, modularPower (11617 ^ 2) i 9410) % 11617 ^ 2 = 35153042 := by
      rw [show (11617 : ℕ) ^ 2 = 134954689 by decide]
      exact ModularSum134954689_9410_11617.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11617 13411 9410 35153042
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11887 + 6262 * 0 = 13669 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11887, modularPower (11887 ^ 2) i 5972) % 11887 ^ 2 = 138459776 := by
      rw [show (11887 : ℕ) ^ 2 = 141300769 by decide]
      exact ModularSum141300769_5972_11887.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11887 13669 5972 138459776
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11987 + 6262 * 0 = 13649 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11987, modularPower (11987 ^ 2) i 11518) % 11987 ^ 2 = 36716181 := by
      rw [show (11987 : ℕ) ^ 2 = 143688169 by decide]
      exact ModularSum143688169_11518_11987.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11987 13649 11518 36716181
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_163861043 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    163861043 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 154862549 163861043 (by decide)
    quartic_zero_three_prime_product_ge_154862549
    candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- A composite quartic zero divisible by 6263 below the resulting
product cutoff has a prime cofactor in the surviving class. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_163861043 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 163861043)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 163861043 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 163861043 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_163861043 hz

end OMA.A284760

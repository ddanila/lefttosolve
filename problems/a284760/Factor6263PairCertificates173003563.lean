import Factor6263PairCertificates163861043
-- Generate modular sums for products in [163861043, 173003563) with
-- screen_6263_prime_pairs.py 9403 173003563 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum88943761_7820_9431
import ModularSum102070609_5416_10103
import ModularSum104264521_6206_10211
import ModularSum109474369_3590_10463
import ModularSum113018161_4410_10631
import ModularSum124567921_8494_11161
import ModularSum129572689_8270_11383
import ModularSum147889921_8356_12161
import ModularSum150381169_7540_12263
import ModularSum150724729_3844_12277
import ModularSum154082569_288_12413
import ModularSum164583241_5038_12829

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 163861043 173003563) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 163861043 173003563 =
      [(9431, 1), (10103, 1), (10211, 1), (10463, 0), (10631, 1), (11161, 0), (11383, 0), (12161,
       0), (12263, 0), (12277, 0), (12413, 0), (12829, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9431 + 6262 * 1 = 18131 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9431, modularPower (9431 ^ 2) i 7820) % 9431 ^ 2 = 78484782 := by
      rw [show (9431 : ℕ) ^ 2 = 88943761 by decide]
      exact ModularSum88943761_7820_9431.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9431 18131 7820 78484782
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10103 + 6262 * 1 = 16987 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10103, modularPower (10103 ^ 2) i 5416) % 10103 ^ 2 = 83501295 := by
      rw [show (10103 : ℕ) ^ 2 = 102070609 by decide]
      exact ModularSum102070609_5416_10103.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10103 16987 5416 83501295
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10211 + 6262 * 1 = 16903 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10211, modularPower (10211 ^ 2) i 6206) % 10211 ^ 2 = 37954287 := by
      rw [show (10211 : ℕ) ^ 2 = 104264521 by decide]
      exact ModularSum104264521_6206_10211.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10211 16903 6206 37954287
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10463 + 6262 * 0 = 15661 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10463, modularPower (10463 ^ 2) i 3590) % 10463 ^ 2 = 19942478 := by
      rw [show (10463 : ℕ) ^ 2 = 109474369 by decide]
      exact ModularSum109474369_3590_10463.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10463 15661 3590 19942478
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10631 + 6262 * 1 = 15731 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10631, modularPower (10631 ^ 2) i 4410) % 10631 ^ 2 = 65540115 := by
      rw [show (10631 : ℕ) ^ 2 = 113018161 by decide]
      exact ModularSum113018161_4410_10631.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10631 15731 4410 65540115
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11161 + 6262 * 0 = 14759 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11161, modularPower (11161 ^ 2) i 8494) % 11161 ^ 2 = 114043098 := by
      rw [show (11161 : ℕ) ^ 2 = 124567921 by decide]
      exact ModularSum124567921_8494_11161.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11161 14759 8494 114043098
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11383 + 6262 * 0 = 14431 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11383, modularPower (11383 ^ 2) i 8270) % 11383 ^ 2 = 105144771 := by
      rw [show (11383 : ℕ) ^ 2 = 129572689 by decide]
      exact ModularSum129572689_8270_11383.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11383 14431 8270 105144771
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12161 + 6262 * 0 = 14033 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12161, modularPower (12161 ^ 2) i 8356) % 12161 ^ 2 = 20539929 := by
      rw [show (12161 : ℕ) ^ 2 = 147889921 by decide]
      exact ModularSum147889921_8356_12161.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12161 14033 8356 20539929
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12263 + 6262 * 0 = 13759 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12263, modularPower (12263 ^ 2) i 7540) % 12263 ^ 2 = 68525644 := by
      rw [show (12263 : ℕ) ^ 2 = 150381169 by decide]
      exact ModularSum150381169_7540_12263.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12263 13759 7540 68525644
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12277 + 6262 * 0 = 13829 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12277, modularPower (12277 ^ 2) i 3844) % 12277 ^ 2 = 119258778 := by
      rw [show (12277 : ℕ) ^ 2 = 150724729 by decide]
      exact ModularSum150724729_3844_12277.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12277 13829 3844 119258778
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12413 + 6262 * 0 = 13397 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12413, modularPower (12413 ^ 2) i 288) % 12413 ^ 2 = 27904424 := by
      rw [show (12413 : ℕ) ^ 2 = 154082569 by decide]
      exact ModularSum154082569_288_12413.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12413 13397 288 27904424
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12829 + 6262 * 0 = 13007 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12829, modularPower (12829 ^ 2) i 5038) % 12829 ^ 2 = 30494533 := by
      rw [show (12829 : ℕ) ^ 2 = 164583241 by decide]
      exact ModularSum164583241_5038_12829.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12829 13007 5038 30494533
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_173003563 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    173003563 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 163861043 173003563 (by decide)
    quartic_zero_three_prime_product_ge_163861043 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_173003563 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 173003563)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 173003563 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 173003563 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_173003563 hz

end OMA.A284760

import Factor6263PairCertificates328251067
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [328251067, 335057861) with
-- screen_6263_prime_pairs.py 10427 335057861 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum113188321_808_10639
import ModularSum120055849_5944_10957
import ModularSum131859289_9942_11483
import ModularSum147792649_8482_12157
import ModularSum152004241_11368_12329
import ModularSum154579489_10228_12433
import ModularSum188485441_10388_13729
import ModularSum192737689_4422_13883
import ModularSum193237801_10398_13901
import ModularSum193571569_12388_13913
import ModularSum217179169_8546_14737
import ModularSum223412809_8648_14947
import ModularSum223711849_5090_14957
import ModularSum227738281_1894_15091
import ModularSum229189321_13370_15139
import ModularSum264160009_15200_16253

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 328251067 335057861 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 328251067 335057861 primePairCandidates500485573 =
      [(10639, 3), (10957, 3), (11483, 2), (12157, 2), (12329, 2), (12433, 2), (13729, 2), (13883,
       2), (13901, 2), (13913, 2), (14737, 1), (14947, 1), (14957, 1), (15091, 1), (15139, 1),
       (16253, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10639 + 6262 * 3 = 31481 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10639, modularPower (10639 ^ 2) i 808) % 10639 ^ 2 = 10447498 := by
      rw [show (10639 : ℕ) ^ 2 = 113188321 by decide]
      exact ModularSum113188321_808_10639.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10639 31481 808 10447498
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10957 + 6262 * 3 = 30161 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10957, modularPower (10957 ^ 2) i 5944) % 10957 ^ 2 = 15635639 := by
      rw [show (10957 : ℕ) ^ 2 = 120055849 by decide]
      exact ModularSum120055849_5944_10957.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10957 30161 5944 15635639
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11483 + 6262 * 2 = 29021 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11483, modularPower (11483 ^ 2) i 9942) % 11483 ^ 2 = 85559833 := by
      rw [show (11483 : ℕ) ^ 2 = 131859289 by decide]
      exact ModularSum131859289_9942_11483.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11483 29021 9942 85559833
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12157 + 6262 * 2 = 27479 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12157, modularPower (12157 ^ 2) i 8482) % 12157 ^ 2 = 19135118 := by
      rw [show (12157 : ℕ) ^ 2 = 147792649 by decide]
      exact ModularSum147792649_8482_12157.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12157 27479 8482 19135118
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12329 + 6262 * 2 = 26701 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12329, modularPower (12329 ^ 2) i 11368) % 12329 ^ 2 = 32795140 := by
      rw [show (12329 : ℕ) ^ 2 = 152004241 by decide]
      exact ModularSum152004241_11368_12329.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12329 26701 11368 32795140
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12433 + 6262 * 2 = 26801 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12433, modularPower (12433 ^ 2) i 10228) % 12433 ^ 2 = 109410400 := by
      rw [show (12433 : ℕ) ^ 2 = 154579489 by decide]
      exact ModularSum154579489_10228_12433.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12433 26801 10228 109410400
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13729 + 6262 * 2 = 24001 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13729, modularPower (13729 ^ 2) i 10388) % 13729 ^ 2 = 154959223 := by
      rw [show (13729 : ℕ) ^ 2 = 188485441 by decide]
      exact ModularSum188485441_10388_13729.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13729 24001 10388 154959223
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13883 + 6262 * 2 = 23857 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13883, modularPower (13883 ^ 2) i 4422) % 13883 ^ 2 = 42204320 := by
      rw [show (13883 : ℕ) ^ 2 = 192737689 by decide]
      exact ModularSum192737689_4422_13883.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13883 23857 4422 42204320
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13901 + 6262 * 2 = 23627 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13901, modularPower (13901 ^ 2) i 10398) % 13901 ^ 2 = 157067399 := by
      rw [show (13901 : ℕ) ^ 2 = 193237801 by decide]
      exact ModularSum193237801_10398_13901.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13901 23627 10398 157067399
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13913 + 6262 * 2 = 23761 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13913, modularPower (13913 ^ 2) i 12388) % 13913 ^ 2 = 161780364 := by
      rw [show (13913 : ℕ) ^ 2 = 193571569 by decide]
      exact ModularSum193571569_12388_13913.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13913 23761 12388 161780364
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14737 + 6262 * 1 = 22483 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14737, modularPower (14737 ^ 2) i 8546) % 14737 ^ 2 = 30800330 := by
      rw [show (14737 : ℕ) ^ 2 = 217179169 by decide]
      exact ModularSum217179169_8546_14737.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14737 22483 8546 30800330
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14947 + 6262 * 1 = 21961 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14947, modularPower (14947 ^ 2) i 8648) % 14947 ^ 2 = 62463513 := by
      rw [show (14947 : ℕ) ^ 2 = 223412809 by decide]
      exact ModularSum223412809_8648_14947.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14947 21961 8648 62463513
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14957 + 6262 * 1 = 22159 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14957, modularPower (14957 ^ 2) i 5090) % 14957 ^ 2 = 143632071 := by
      rw [show (14957 : ℕ) ^ 2 = 223711849 by decide]
      exact ModularSum223711849_5090_14957.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14957 22159 5090 143632071
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15091 + 6262 * 1 = 21839 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15091, modularPower (15091 ^ 2) i 1894) % 15091 ^ 2 = 78141198 := by
      rw [show (15091 : ℕ) ^ 2 = 227738281 by decide]
      exact ModularSum227738281_1894_15091.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15091 21839 1894 78141198
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15139 + 6262 * 1 = 22123 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15139, modularPower (15139 ^ 2) i 13370) % 15139 ^ 2 = 107774541 := by
      rw [show (15139 : ℕ) ^ 2 = 229189321 by decide]
      exact ModularSum229189321_13370_15139.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15139 22123 13370 107774541
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16253 + 6262 * 1 = 20357 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16253, modularPower (16253 ^ 2) i 15200) % 16253 ^ 2 = 157930401 := by
      rw [show (16253 : ℕ) ^ 2 = 264160009 by decide]
      exact ModularSum264160009_15200_16253.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16253 20357 15200 157930401
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_335057861 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    335057861 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 328251067 335057861 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_328251067 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_335057861 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 335057861)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 335057861 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 335057861 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_335057861 hz

end OMA.A284760

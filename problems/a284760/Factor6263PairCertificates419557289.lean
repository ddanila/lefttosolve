import Factor6263PairCertificates416169547
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [416169547, 419557289) with
-- screen_6263_prime_pairs.py 10831 419557289 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum132043081_2978_11491
import ModularSum192737689_6678_13883
import ModularSum214827649_14250_14657
import ModularSum217297081_6544_14741

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 416169547 419557289 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 416169547 419557289 primePairCandidates592076615 =
      [(11491, 4), (13883, 3), (14657, 2), (14741, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 11491 + 6262 * 4 = 36217 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11491, modularPower (11491 ^ 2) i 2978) % 11491 ^ 2 = 27360071 := by
      rw [show (11491 : ℕ) ^ 2 = 132043081 by decide]
      exact ModularSum132043081_2978_11491.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11491 36217 2978 27360071
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13883 + 6262 * 3 = 30119 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13883, modularPower (13883 ^ 2) i 6678) % 13883 ^ 2 = 103692127 := by
      rw [show (13883 : ℕ) ^ 2 = 192737689 by decide]
      exact ModularSum192737689_6678_13883.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13883 30119 6678 103692127
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14657 + 6262 * 2 = 28411 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14657, modularPower (14657 ^ 2) i 14250) % 14657 ^ 2 = 181160520 := by
      rw [show (14657 : ℕ) ^ 2 = 214827649 by decide]
      exact ModularSum214827649_14250_14657.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14657 28411 14250 181160520
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14741 + 6262 * 2 = 28309 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14741, modularPower (14741 ^ 2) i 6544) % 14741 ^ 2 = 152702019 := by
      rw [show (14741 : ℕ) ^ 2 = 217297081 by decide]
      exact ModularSum217297081_6544_14741.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14741 28309 6544 152702019
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_419557289 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    419557289 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 416169547 419557289 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_416169547 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_419557289 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 419557289)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 419557289 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 419557289 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_419557289 hz

end OMA.A284760

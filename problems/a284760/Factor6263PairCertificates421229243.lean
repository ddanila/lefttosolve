import Factor6263PairCertificates420020677
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [420020677, 421229243) with
-- screen_6263_prime_pairs.py 10831 421229243 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum119661721_4426_10939
import ModularSum145709041_5226_12071
import ModularSum148913209_5986_12203
import ModularSum186295201_7888_13649
import ModularSum309724801_13208_17599

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 420020677 421229243 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 420020677 421229243 primePairCandidates592076615 =
      [(10939, 4), (12071, 3), (12203, 3), (13649, 3), (17599, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 10939 + 6262 * 4 = 38447 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10939, modularPower (10939 ^ 2) i 4426) % 10939 ^ 2 = 117156690 := by
      rw [show (10939 : ℕ) ^ 2 = 119661721 by decide]
      exact ModularSum119661721_4426_10939.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10939 38447 4426 117156690
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12071 + 6262 * 3 = 34883 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12071, modularPower (12071 ^ 2) i 5226) % 12071 ^ 2 = 105464327 := by
      rw [show (12071 : ℕ) ^ 2 = 145709041 by decide]
      exact ModularSum145709041_5226_12071.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12071 34883 5226 105464327
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12203 + 6262 * 3 = 34421 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12203, modularPower (12203 ^ 2) i 5986) % 12203 ^ 2 = 120858512 := by
      rw [show (12203 : ℕ) ^ 2 = 148913209 by decide]
      exact ModularSum148913209_5986_12203.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12203 34421 5986 120858512
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13649 + 6262 * 3 = 30773 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13649, modularPower (13649 ^ 2) i 7888) % 13649 ^ 2 = 174297730 := by
      rw [show (13649 : ℕ) ^ 2 = 186295201 by decide]
      exact ModularSum186295201_7888_13649.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13649 30773 7888 174297730
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17599 + 6262 * 2 = 23911 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17599, modularPower (17599 ^ 2) i 13208) % 17599 ^ 2 = 7092397 := by
      rw [show (17599 : ℕ) ^ 2 = 309724801 by decide]
      exact ModularSum309724801_13208_17599.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17599 23911 13208 7092397
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_421229243 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    421229243 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 420020677 421229243 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_420020677 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_421229243 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 421229243)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 421229243 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 421229243 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_421229243 hz

end OMA.A284760

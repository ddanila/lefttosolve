import Factor6263PairCertificates524301763
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [524301763, 525792119) with
-- screen_6263_prime_pairs.py 11003 525792119 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum173633329_3592_13177
import ModularSum325477681_10428_18041
import ModularSum326777929_1488_18077
import ModularSum437688241_10288_20921
import ModularSum518427361_5586_22769

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 524301763 525792119 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 524301763 525792119 primePairCandidates672272297 =
      [(13177, 4), (18041, 2), (18077, 2), (20921, 2), (22769, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 13177 + 6262 * 4 = 39821 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13177, modularPower (13177 ^ 2) i 3592) % 13177 ^ 2 = 161141533 := by
      rw [show (13177 : ℕ) ^ 2 = 173633329 by decide]
      exact ModularSum173633329_3592_13177.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13177 39821 3592 161141533
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18041 + 6262 * 2 = 29137 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18041, modularPower (18041 ^ 2) i 10428) % 18041 ^ 2 = 261197598 := by
      rw [show (18041 : ℕ) ^ 2 = 325477681 by decide]
      exact ModularSum325477681_10428_18041.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18041 29137 10428 261197598
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18077 + 6262 * 2 = 29009 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18077, modularPower (18077 ^ 2) i 1488) % 18077 ^ 2 = 241562951 := by
      rw [show (18077 : ℕ) ^ 2 = 326777929 by decide]
      exact ModularSum326777929_1488_18077.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18077 29009 1488 241562951
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20921 + 6262 * 2 = 25117 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20921, modularPower (20921 ^ 2) i 10288) % 20921 ^ 2 = 81403611 := by
      rw [show (20921 : ℕ) ^ 2 = 437688241 by decide]
      exact ModularSum437688241_10288_20921.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20921 25117 10288 81403611
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 22769 + 6262 * 1 = 23027 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 22769, modularPower (22769 ^ 2) i 5586) % 22769 ^ 2 = 150047710 := by
      rw [show (22769 : ℕ) ^ 2 = 518427361 by decide]
      exact ModularSum518427361_5586_22769.residue
    exact not_quartic_zero_three_primes_of_middle_sum 22769 23027 5586 150047710
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_525792119 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    525792119 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 524301763 525792119 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_524301763 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_525792119 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 525792119)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 525792119 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 525792119 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_525792119 hz

end OMA.A284760

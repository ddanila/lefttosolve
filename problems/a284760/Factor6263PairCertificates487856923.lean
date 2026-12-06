import Factor6263PairCertificates481043867
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [481043867, 487856923) with
-- screen_6263_prime_pairs.py 10831 487856923 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum130484929_2118_11423
import ModularSum139877929_1892_11827
import ModularSum171845881_8216_13109
import ModularSum176810209_7318_13297
import ModularSum207561649_8344_14407
import ModularSum211324369_9178_14537
import ModularSum221384641_14736_14879
import ModularSum266309761_8012_16319

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 481043867 487856923 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 481043867 487856923 primePairCandidates592076615 =
      [(11423, 5), (11827, 4), (13109, 4), (13297, 4), (14407, 3), (14537, 3), (14879, 3), (16319,
       3)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 11423 + 6262 * 5 = 42557 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11423, modularPower (11423 ^ 2) i 2118) % 11423 ^ 2 = 67281470 := by
      rw [show (11423 : ℕ) ^ 2 = 130484929 by decide]
      exact ModularSum130484929_2118_11423.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11423 42557 2118 67281470
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11827 + 6262 * 4 = 41143 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11827, modularPower (11827 ^ 2) i 1892) % 11827 ^ 2 = 114118723 := by
      rw [show (11827 : ℕ) ^ 2 = 139877929 by decide]
      exact ModularSum139877929_1892_11827.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11827 41143 1892 114118723
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13109 + 6262 * 4 = 37021 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13109, modularPower (13109 ^ 2) i 8216) % 13109 ^ 2 = 171360848 := by
      rw [show (13109 : ℕ) ^ 2 = 171845881 by decide]
      exact ModularSum171845881_8216_13109.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13109 37021 8216 171360848
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13297 + 6262 * 4 = 36191 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13297, modularPower (13297 ^ 2) i 7318) % 13297 ^ 2 = 46087402 := by
      rw [show (13297 : ℕ) ^ 2 = 176810209 by decide]
      exact ModularSum176810209_7318_13297.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13297 36191 7318 46087402
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14407 + 6262 * 3 = 33623 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14407, modularPower (14407 ^ 2) i 8344) % 14407 ^ 2 = 207302323 := by
      rw [show (14407 : ℕ) ^ 2 = 207561649 by decide]
      exact ModularSum207561649_8344_14407.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14407 33623 8344 207302323
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14537 + 6262 * 3 = 33091 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14537, modularPower (14537 ^ 2) i 9178) % 14537 ^ 2 = 71769169 := by
      rw [show (14537 : ℕ) ^ 2 = 211324369 by decide]
      exact ModularSum211324369_9178_14537.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14537 33091 9178 71769169
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14879 + 6262 * 3 = 32609 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14879, modularPower (14879 ^ 2) i 14736) % 14879 ^ 2 = 137258775 := by
      rw [show (14879 : ℕ) ^ 2 = 221384641 by decide]
      exact ModularSum221384641_14736_14879.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14879 32609 14736 137258775
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16319 + 6262 * 3 = 29641 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16319, modularPower (16319 ^ 2) i 8012) % 16319 ^ 2 = 43457497 := by
      rw [show (16319 : ℕ) ^ 2 = 266309761 by decide]
      exact ModularSum266309761_8012_16319.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16319 29641 8012 43457497
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_487856923 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    487856923 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 481043867 487856923 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_481043867 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_487856923 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 487856923)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 487856923 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 487856923 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_487856923 hz

end OMA.A284760

import Factor6263PairCertificates400808861
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [400808861, 404396987) with
-- screen_6263_prime_pairs.py 10427 404396987 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum164429329_12464_12823
import ModularSum245454889_10144_15667
import ModularSum263445361_3656_16231
import ModularSum290804809_11584_17053

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 400808861 404396987 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 400808861 404396987 primePairCandidates500485573 =
      [(12823, 3), (15667, 2), (16231, 2), (17053, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 12823 + 6262 * 3 = 31321 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12823, modularPower (12823 ^ 2) i 12464) % 12823 ^ 2 = 5206138 := by
      rw [show (12823 : ℕ) ^ 2 = 164429329 by decide]
      exact ModularSum164429329_12464_12823.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12823 31321 12464 5206138
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15667 + 6262 * 2 = 25583 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15667, modularPower (15667 ^ 2) i 10144) % 15667 ^ 2 = 8898856 := by
      rw [show (15667 : ℕ) ^ 2 = 245454889 by decide]
      exact ModularSum245454889_10144_15667.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15667 25583 10144 8898856
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16231 + 6262 * 2 = 24733 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16231, modularPower (16231 ^ 2) i 3656) % 16231 ^ 2 = 185082093 := by
      rw [show (16231 : ℕ) ^ 2 = 263445361 by decide]
      exact ModularSum263445361_3656_16231.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16231 24733 3656 185082093
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17053 + 6262 * 2 = 23561 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17053, modularPower (17053 ^ 2) i 11584) % 17053 ^ 2 = 265003620 := by
      rw [show (17053 : ℕ) ^ 2 = 290804809 by decide]
      exact ModularSum290804809_11584_17053.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17053 23561 11584 265003620
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_404396987 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    404396987 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 400808861 404396987 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_400808861 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_404396987 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 404396987)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 404396987 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 404396987 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_404396987 hz

end OMA.A284760

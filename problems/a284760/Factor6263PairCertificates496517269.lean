import Factor6263PairCertificates493705631
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [493705631, 496517269) with
-- screen_6263_prime_pairs.py 10831 496517269 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum151314601_3736_12301
import ModularSum162894169_10598_12763
import ModularSum292991689_1442_17117
import ModularSum450585529_17254_21227

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 493705631 496517269 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 493705631 496517269 primePairCandidates592076615 =
      [(12301, 4), (12763, 4), (17117, 2), (21227, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 12301 + 6262 * 4 = 40253 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12301, modularPower (12301 ^ 2) i 3736) % 12301 ^ 2 = 136848625 := by
      rw [show (12301 : ℕ) ^ 2 = 151314601 by decide]
      exact ModularSum151314601_3736_12301.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12301 40253 3736 136848625
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12763 + 6262 * 4 = 38791 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12763, modularPower (12763 ^ 2) i 10598) % 12763 ^ 2 = 93795287 := by
      rw [show (12763 : ℕ) ^ 2 = 162894169 by decide]
      exact ModularSum162894169_10598_12763.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12763 38791 10598 93795287
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17117 + 6262 * 2 = 28843 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17117, modularPower (17117 ^ 2) i 1442) % 17117 ^ 2 = 160951151 := by
      rw [show (17117 : ℕ) ^ 2 = 292991689 by decide]
      exact ModularSum292991689_1442_17117.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17117 28843 1442 160951151
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 21227 + 6262 * 1 = 23269 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21227, modularPower (21227 ^ 2) i 17254) % 21227 ^ 2 = 252240441 := by
      rw [show (21227 : ℕ) ^ 2 = 450585529 by decide]
      exact ModularSum450585529_17254_21227.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21227 23269 17254 252240441
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_496517269 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    496517269 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 493705631 496517269 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_493705631 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_496517269 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 496517269)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 496517269 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 496517269 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_496517269 hz

end OMA.A284760

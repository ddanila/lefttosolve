import Factor6263PairCertificates517689091
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [517689091, 518290243) with
-- screen_6263_prime_pairs.py 11003 518290243 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum180929401_160_13451
import ModularSum281803369_12950_16787
import ModularSum327211921_6802_18089
import ModularSum481495249_17968_21943

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 517689091 518290243 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 517689091 518290243 primePairCandidates672272297 =
      [(13451, 4), (16787, 3), (18089, 2), (21943, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 13451 + 6262 * 4 = 38501 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13451, modularPower (13451 ^ 2) i 160) % 13451 ^ 2 = 139083340 := by
      rw [show (13451 : ℕ) ^ 2 = 180929401 by decide]
      exact ModularSum180929401_160_13451.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13451 38501 160 139083340
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16787 + 6262 * 3 = 30851 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16787, modularPower (16787 ^ 2) i 12950) % 16787 ^ 2 = 103794021 := by
      rw [show (16787 : ℕ) ^ 2 = 281803369 by decide]
      exact ModularSum281803369_12950_16787.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16787 30851 12950 103794021
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18089 + 6262 * 2 = 28619 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18089, modularPower (18089 ^ 2) i 6802) % 18089 ^ 2 = 285317797 := by
      rw [show (18089 : ℕ) ^ 2 = 327211921 by decide]
      exact ModularSum327211921_6802_18089.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18089 28619 6802 285317797
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 21943 + 6262 * 2 = 23609 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21943, modularPower (21943 ^ 2) i 17968) % 21943 ^ 2 = 17115540 := by
      rw [show (21943 : ℕ) ^ 2 = 481495249 by decide]
      exact ModularSum481495249_17968_21943.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21943 23609 17968 17115540
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_518290243 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    518290243 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 517689091 518290243 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_517689091 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_518290243 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 518290243)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 518290243 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 518290243 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_518290243 hz

end OMA.A284760

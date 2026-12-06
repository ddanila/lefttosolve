import Factor6263PairCertificates178226071
-- Generate modular sums for products in [178226071, 183191837) with
-- screen_6263_prime_pairs.py 9403 183191837 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum91145209_9340_9547
import ModularSum91221601_6978_9551
import ModularSum97160449_4758_9857
import ModularSum105001009_7130_10247
import ModularSum153239641_8200_12379
import ModularSum175801081_7080_13259

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 178226071 183191837) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 178226071 183191837 =
      [(9547, 1), (9551, 1), (9857, 1), (10247, 1), (12379, 0), (13259, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9547 + 6262 * 1 = 19031 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9547, modularPower (9547 ^ 2) i 9340) % 9547 ^ 2 = 83307122 := by
      rw [show (9547 : ℕ) ^ 2 = 91145209 by decide]
      exact ModularSum91145209_9340_9547.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9547 19031 9340 83307122
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9551 + 6262 * 1 = 18787 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9551, modularPower (9551 ^ 2) i 6978) % 9551 ^ 2 = 3027667 := by
      rw [show (9551 : ℕ) ^ 2 = 91221601 by decide]
      exact ModularSum91221601_6978_9551.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9551 18787 6978 3027667
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9857 + 6262 * 1 = 18287 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9857, modularPower (9857 ^ 2) i 4758) % 9857 ^ 2 = 56608751 := by
      rw [show (9857 : ℕ) ^ 2 = 97160449 by decide]
      exact ModularSum97160449_4758_9857.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9857 18287 4758 56608751
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10247 + 6262 * 1 = 17393 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10247, modularPower (10247 ^ 2) i 7130) % 10247 ^ 2 = 61522988 := by
      rw [show (10247 : ℕ) ^ 2 = 105001009 by decide]
      exact ModularSum105001009_7130_10247.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10247 17393 7130 61522988
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12379 + 6262 * 0 = 14747 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12379, modularPower (12379 ^ 2) i 8200) % 12379 ^ 2 = 100009941 := by
      rw [show (12379 : ℕ) ^ 2 = 153239641 by decide]
      exact ModularSum153239641_8200_12379.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12379 14747 8200 100009941
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 13259 + 6262 * 0 = 13619 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13259, modularPower (13259 ^ 2) i 7080) % 13259 ^ 2 = 155833027 := by
      rw [show (13259 : ℕ) ^ 2 = 175801081 by decide]
      exact ModularSum175801081_7080_13259.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13259 13619 7080 155833027
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_183191837 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    183191837 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 178226071 183191837 (by decide)
    quartic_zero_three_prime_product_ge_178226071 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_183191837 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 183191837)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 183191837 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 183191837 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_183191837 hz

end OMA.A284760

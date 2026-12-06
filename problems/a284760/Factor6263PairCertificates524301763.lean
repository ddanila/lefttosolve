import Factor6263PairCertificates523738183
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [523738183, 524301763) with
-- screen_6263_prime_pairs.py 11003 524301763 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum137288089_7730_11717
import ModularSum202236841_10598_14221
import ModularSum334414369_5446_18287

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 523738183 524301763 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 523738183 524301763 primePairCandidates672272297 =
      [(11717, 5), (14221, 4), (18287, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 11717 + 6262 * 5 = 44699 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11717, modularPower (11717 ^ 2) i 7730) % 11717 ^ 2 = 5495273 := by
      rw [show (11717 : ℕ) ^ 2 = 137288089 by decide]
      exact ModularSum137288089_7730_11717.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11717 44699 7730 5495273
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14221 + 6262 * 4 = 36847 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14221, modularPower (14221 ^ 2) i 10598) % 14221 ^ 2 = 142394873 := by
      rw [show (14221 : ℕ) ^ 2 = 202236841 by decide]
      exact ModularSum202236841_10598_14221.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14221 36847 10598 142394873
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18287 + 6262 * 2 = 28643 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18287, modularPower (18287 ^ 2) i 5446) % 18287 ^ 2 = 234987950 := by
      rw [show (18287 : ℕ) ^ 2 = 334414369 by decide]
      exact ModularSum334414369_5446_18287.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18287 28643 5446 234987950
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_524301763 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    524301763 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 523738183 524301763 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_523738183 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_524301763 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 524301763)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 524301763 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 524301763 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_524301763 hz

end OMA.A284760

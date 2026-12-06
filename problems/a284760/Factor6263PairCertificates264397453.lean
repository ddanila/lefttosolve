import Factor6263PairCertificates262825691
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [262825691, 264397453) with
-- screen_6263_prime_pairs.py 9803 264397453 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum151314601_8818_12301
import ModularSum178676689_6506_13367
import ModularSum187169761_2890_13681
import ModularSum215590489_1388_14683

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 262825691 264397453 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 262825691 264397453 primePairCandidates341644353 =
      [(12301, 1), (13367, 1), (13681, 1), (14683, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 12301 + 6262 * 1 = 21467 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12301, modularPower (12301 ^ 2) i 8818) % 12301 ^ 2 = 20628777 := by
      rw [show (12301 : ℕ) ^ 2 = 151314601 by decide]
      exact ModularSum151314601_8818_12301.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12301 21467 8818 20628777
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13367 + 6262 * 1 = 19763 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13367, modularPower (13367 ^ 2) i 6506) % 13367 ^ 2 = 134030909 := by
      rw [show (13367 : ℕ) ^ 2 = 178676689 by decide]
      exact ModularSum178676689_6506_13367.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13367 19763 6506 134030909
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13681 + 6262 * 1 = 19211 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13681, modularPower (13681 ^ 2) i 2890) % 13681 ^ 2 = 168714092 := by
      rw [show (13681 : ℕ) ^ 2 = 187169761 by decide]
      exact ModularSum187169761_2890_13681.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13681 19211 2890 168714092
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14683 + 6262 * 1 = 17929 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14683, modularPower (14683 ^ 2) i 1388) % 14683 ^ 2 = 110210598 := by
      rw [show (14683 : ℕ) ^ 2 = 215590489 by decide]
      exact ModularSum215590489_1388_14683.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14683 17929 1388 110210598
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_264397453 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    264397453 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 262825691 264397453 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_262825691 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_264397453 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 264397453)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 264397453 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 264397453 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_264397453 hz

end OMA.A284760

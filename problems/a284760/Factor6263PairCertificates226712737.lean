import Factor6263PairCertificates223969981
import Factor6263PairScreen272543587
import PrimeBatch9600
-- Generate modular sums for products in [223969981, 226712737) with
-- screen_6263_prime_pairs.py 9601 226712737 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum119617969_10478_10937
import ModularSum121066009_4232_11003
import ModularSum130210921_8548_11411
import ModularSum180015889_10784_13417

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9601 223969981 226712737 primePairCandidates272543587) :
    let r := partnerAtLeast 9601 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9601 223969981 226712737 primePairCandidates272543587 =
      [(10937, 1), (11003, 1), (11411, 1), (13417, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9601 10937 + 6262 * 1 = 20599 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10937, modularPower (10937 ^ 2) i 10478) % 10937 ^ 2 = 58819186 := by
      rw [show (10937 : ℕ) ^ 2 = 119617969 by decide]
      exact ModularSum119617969_10478_10937.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10937 20599 10478 58819186
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11003 + 6262 * 1 = 20443 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11003, modularPower (11003 ^ 2) i 4232) % 11003 ^ 2 = 19849412 := by
      rw [show (11003 : ℕ) ^ 2 = 121066009 by decide]
      exact ModularSum121066009_4232_11003.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11003 20443 4232 19849412
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11411 + 6262 * 1 = 19717 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11411, modularPower (11411 ^ 2) i 8548) % 11411 ^ 2 = 1757294 := by
      rw [show (11411 : ℕ) ^ 2 = 130210921 by decide]
      exact ModularSum130210921_8548_11411.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11411 19717 8548 1757294
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 13417 + 6262 * 1 = 16693 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13417, modularPower (13417 ^ 2) i 10784) % 13417 ^ 2 = 2951740 := by
      rw [show (13417 : ℕ) ^ 2 = 180015889 by decide]
      exact ModularSum180015889_10784_13417.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13417 16693 10784 2951740
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_226712737 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    226712737 ≤ q * r := by
  have hqlo : 9601 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9601 272543587 3454 3 223969981 226712737 primePairCandidates272543587
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage272543587 quartic_zero_three_prime_product_ge_223969981 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_226712737 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 226712737)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 226712737 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 226712737 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_226712737 hz

end OMA.A284760

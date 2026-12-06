import Factor6263PairCertificates527445287
import Factor6263PairScreen672272297
import PrimeBatch11200
-- Generate modular sums for products in [527445287, 530087851) with
-- screen_6263_prime_pairs.py 11003 530087851 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum132319009_3664_11503
import ModularSum189915961_5698_13781
import ModularSum232288081_358_15241
import ModularSum288354361_14654_16981
import ModularSum304258249_16642_17443
import ModularSum370524001_9196_19249
import ModularSum446096641_16228_21121

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 527445287 530087851 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 527445287 530087851 primePairCandidates672272297 =
      [(11071, 5), (11503, 5), (13781, 4), (15241, 3), (16981, 3), (17443, 3), (19249, 2), (21121,
       2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 11071 + 6262 * 5 = 47857 := by decide +kernel
    rw [he]
    intro hz
    have hex := eq_6263_of_prime_dvd_lt_11213_of_quartic_zero (6263 * (11071 * 47857)) 11071
      (by decide) ⟨1659146508380, by decide⟩ hq (by decide)
      (dvd_mul_of_dvd_right (dvd_mul_right 11071 47857) 6263) hz
    exact (by decide : (11071 : ℕ) ≠ 6263) hex
  · have he : partnerAtLeast 11003 11503 + 6262 * 5 = 45959 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11503, modularPower (11503 ^ 2) i 3664) % 11503 ^ 2 = 13435504 := by
      rw [show (11503 : ℕ) ^ 2 = 132319009 by decide]
      exact ModularSum132319009_3664_11503.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11503 45959 3664 13435504
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13781 + 6262 * 4 = 38287 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13781, modularPower (13781 ^ 2) i 5698) % 13781 ^ 2 = 176410581 := by
      rw [show (13781 : ℕ) ^ 2 = 189915961 by decide]
      exact ModularSum189915961_5698_13781.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13781 38287 5698 176410581
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 15241 + 6262 * 3 = 34607 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15241, modularPower (15241 ^ 2) i 358) % 15241 ^ 2 = 118864559 := by
      rw [show (15241 : ℕ) ^ 2 = 232288081 by decide]
      exact ModularSum232288081_358_15241.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15241 34607 358 118864559
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16981 + 6262 * 3 = 31159 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16981, modularPower (16981 ^ 2) i 14654) % 16981 ^ 2 = 272103544 := by
      rw [show (16981 : ℕ) ^ 2 = 288354361 by decide]
      exact ModularSum288354361_14654_16981.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16981 31159 14654 272103544
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 17443 + 6262 * 3 = 30389 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17443, modularPower (17443 ^ 2) i 16642) % 17443 ^ 2 = 260528648 := by
      rw [show (17443 : ℕ) ^ 2 = 304258249 by decide]
      exact ModularSum304258249_16642_17443.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17443 30389 16642 260528648
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 19249 + 6262 * 2 = 27449 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19249, modularPower (19249 ^ 2) i 9196) % 19249 ^ 2 = 114435305 := by
      rw [show (19249 : ℕ) ^ 2 = 370524001 by decide]
      exact ModularSum370524001_9196_19249.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19249 27449 9196 114435305
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 21121 + 6262 * 2 = 24977 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21121, modularPower (21121 ^ 2) i 16228) % 21121 ^ 2 = 82245174 := by
      rw [show (21121 : ℕ) ^ 2 = 446096641 by decide]
      exact ModularSum446096641_16228_21121.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21121 24977 16228 82245174
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_530087851 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    530087851 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero _ q hn ho hq (by omega)
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 527445287 530087851 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_527445287 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_530087851 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 530087851)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 530087851 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 530087851 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_530087851 hz

end OMA.A284760

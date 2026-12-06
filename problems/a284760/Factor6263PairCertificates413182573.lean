import Factor6263PairCertificates411009659
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [411009659, 413182573) with
-- screen_6263_prime_pairs.py 10427 413182573 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum108722329_3246_10427
import ModularSum140161921_14_11839
import ModularSum262083721_3698_16189
import ModularSum319730161_6908_17881
import ModularSum321807721_3998_17939
import ModularSum357852889_13410_18917

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 411009659 413182573 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 411009659 413182573 primePairCandidates500485573 =
      [(10427, 4), (11839, 3), (16189, 2), (17881, 2), (17939, 2), (18917, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10427 + 6262 * 4 = 39607 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10427, modularPower (10427 ^ 2) i 3246) % 10427 ^ 2 = 43146926 := by
      rw [show (10427 : ℕ) ^ 2 = 108722329 by decide]
      exact ModularSum108722329_3246_10427.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10427 39607 3246 43146926
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11839 + 6262 * 3 = 34843 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11839, modularPower (11839 ^ 2) i 14) % 11839 ^ 2 = 116815413 := by
      rw [show (11839 : ℕ) ^ 2 = 140161921 by decide]
      exact ModularSum140161921_14_11839.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11839 34843 14 116815413
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16189 + 6262 * 2 = 25447 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16189, modularPower (16189 ^ 2) i 3698) % 16189 ^ 2 = 228621058 := by
      rw [show (16189 : ℕ) ^ 2 = 262083721 by decide]
      exact ModularSum262083721_3698_16189.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16189 25447 3698 228621058
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17881 + 6262 * 2 = 23017 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17881, modularPower (17881 ^ 2) i 6908) % 17881 ^ 2 = 251943290 := by
      rw [show (17881 : ℕ) ^ 2 = 319730161 by decide]
      exact ModularSum319730161_6908_17881.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17881 23017 6908 251943290
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17939 + 6262 * 2 = 23011 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17939, modularPower (17939 ^ 2) i 3998) % 17939 ^ 2 = 129968055 := by
      rw [show (17939 : ℕ) ^ 2 = 321807721 by decide]
      exact ModularSum321807721_3998_17939.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17939 23011 3998 129968055
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18917 + 6262 * 1 = 21727 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18917, modularPower (18917 ^ 2) i 13410) % 18917 ^ 2 = 187429636 := by
      rw [show (18917 : ℕ) ^ 2 = 357852889 by decide]
      exact ModularSum357852889_13410_18917.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18917 21727 13410 187429636
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_413182573 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    413182573 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 411009659 413182573 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_411009659 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_413182573 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 413182573)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 413182573 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 413182573 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_413182573 hz

end OMA.A284760

import Factor6263PairCertificates392017013
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [392017013, 400808861) with
-- screen_6263_prime_pairs.py 10427 400808861 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum118875409_8402_10903
import ModularSum142157929_2086_11923
import ModularSum149793121_2704_12239
import ModularSum154082569_3658_12413
import ModularSum175324081_7824_13241
import ModularSum207561649_2570_14407
import ModularSum221384641_14238_14879
import ModularSum237992329_11524_15427
import ModularSum295530481_16786_17191
import ModularSum310570129_9808_17623
import ModularSum333172009_8600_18253
import ModularSum356039161_4404_18869
import ModularSum359443681_16938_18959
import ModularSum375623161_4078_19381

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 392017013 400808861 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 392017013 400808861 primePairCandidates500485573 =
      [(10903, 4), (11923, 3), (12239, 3), (12413, 3), (13241, 3), (14407, 2), (14879, 2), (15427,
       2), (17191, 2), (17623, 1), (18253, 1), (18869, 1), (18959, 1), (19381, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10903 + 6262 * 4 = 36187 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10903, modularPower (10903 ^ 2) i 8402) % 10903 ^ 2 = 43230395 := by
      rw [show (10903 : ℕ) ^ 2 = 118875409 by decide]
      exact ModularSum118875409_8402_10903.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10903 36187 8402 43230395
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11923 + 6262 * 3 = 33503 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11923, modularPower (11923 ^ 2) i 2086) % 11923 ^ 2 = 65493039 := by
      rw [show (11923 : ℕ) ^ 2 = 142157929 by decide]
      exact ModularSum142157929_2086_11923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11923 33503 2086 65493039
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12239 + 6262 * 3 = 32441 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12239, modularPower (12239 ^ 2) i 2704) % 12239 ^ 2 = 65686713 := by
      rw [show (12239 : ℕ) ^ 2 = 149793121 by decide]
      exact ModularSum149793121_2704_12239.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12239 32441 2704 65686713
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12413 + 6262 * 3 = 32183 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12413, modularPower (12413 ^ 2) i 3658) % 12413 ^ 2 = 120840555 := by
      rw [show (12413 : ℕ) ^ 2 = 154082569 by decide]
      exact ModularSum154082569_3658_12413.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12413 32183 3658 120840555
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13241 + 6262 * 3 = 29629 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13241, modularPower (13241 ^ 2) i 7824) % 13241 ^ 2 = 109238250 := by
      rw [show (13241 : ℕ) ^ 2 = 175324081 by decide]
      exact ModularSum175324081_7824_13241.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13241 29629 7824 109238250
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14407 + 6262 * 2 = 27361 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14407, modularPower (14407 ^ 2) i 2570) % 14407 ^ 2 = 160753306 := by
      rw [show (14407 : ℕ) ^ 2 = 207561649 by decide]
      exact ModularSum207561649_2570_14407.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14407 27361 2570 160753306
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14879 + 6262 * 2 = 26347 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14879, modularPower (14879 ^ 2) i 14238) % 14879 ^ 2 = 208692854 := by
      rw [show (14879 : ℕ) ^ 2 = 221384641 by decide]
      exact ModularSum221384641_14238_14879.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14879 26347 14238 208692854
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15427 + 6262 * 2 = 25679 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15427, modularPower (15427 ^ 2) i 11524) % 15427 ^ 2 = 96295334 := by
      rw [show (15427 : ℕ) ^ 2 = 237992329 by decide]
      exact ModularSum237992329_11524_15427.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15427 25679 11524 96295334
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17191 + 6262 * 2 = 22973 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17191, modularPower (17191 ^ 2) i 16786) % 17191 ^ 2 = 22778075 := by
      rw [show (17191 : ℕ) ^ 2 = 295530481 by decide]
      exact ModularSum295530481_16786_17191.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17191 22973 16786 22778075
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17623 + 6262 * 1 = 22283 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17623, modularPower (17623 ^ 2) i 9808) % 17623 ^ 2 = 95728136 := by
      rw [show (17623 : ℕ) ^ 2 = 310570129 by decide]
      exact ModularSum310570129_9808_17623.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17623 22283 9808 95728136
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18253 + 6262 * 1 = 21529 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18253, modularPower (18253 ^ 2) i 8600) % 18253 ^ 2 = 93218071 := by
      rw [show (18253 : ℕ) ^ 2 = 333172009 by decide]
      exact ModularSum333172009_8600_18253.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18253 21529 8600 93218071
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18869 + 6262 * 1 = 21089 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18869, modularPower (18869 ^ 2) i 4404) % 18869 ^ 2 = 324603407 := by
      rw [show (18869 : ℕ) ^ 2 = 356039161 by decide]
      exact ModularSum356039161_4404_18869.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18869 21089 4404 324603407
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18959 + 6262 * 1 = 21013 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18959, modularPower (18959 ^ 2) i 16938) % 18959 ^ 2 = 22940390 := by
      rw [show (18959 : ℕ) ^ 2 = 359443681 by decide]
      exact ModularSum359443681_16938_18959.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18959 21013 16938 22940390
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 19381 + 6262 * 1 = 20507 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19381, modularPower (19381 ^ 2) i 4078) % 19381 ^ 2 = 373239298 := by
      rw [show (19381 : ℕ) ^ 2 = 375623161 by decide]
      exact ModularSum375623161_4078_19381.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19381 20507 4078 373239298
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_400808861 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    400808861 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 392017013 400808861 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_392017013 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_400808861 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 400808861)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 400808861 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 400808861 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_400808861 hz

end OMA.A284760

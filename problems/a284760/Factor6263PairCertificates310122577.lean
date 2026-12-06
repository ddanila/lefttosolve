import Factor6263PairCertificates307404869
import Factor6263PairScreen423970931
import PrimeBatch10200
-- Generate modular sums for products in [307404869, 310122577) with
-- screen_6263_prime_pairs.py 10211 310122577 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum115326121_7442_10739
import ModularSum122036209_7756_11047
import ModularSum142253329_5456_11927
import ModularSum166229449_8804_12893
import ModularSum228947161_1214_15131
import ModularSum280462009_12416_16747

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10211 307404869 310122577 primePairCandidates423970931) :
    let r := partnerAtLeast 10211 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10211 307404869 310122577 primePairCandidates423970931 =
      [(10739, 2), (11047, 2), (11927, 2), (12893, 2), (15131, 1), (16747, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10211 10739 + 6262 * 2 = 28649 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10739, modularPower (10739 ^ 2) i 7442) % 10739 ^ 2 = 39014787 := by
      rw [show (10739 : ℕ) ^ 2 = 115326121 by decide]
      exact ModularSum115326121_7442_10739.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10739 28649 7442 39014787
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11047 + 6262 * 2 = 27827 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11047, modularPower (11047 ^ 2) i 7756) % 11047 ^ 2 = 114259121 := by
      rw [show (11047 : ℕ) ^ 2 = 122036209 by decide]
      exact ModularSum122036209_7756_11047.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11047 27827 7756 114259121
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11927 + 6262 * 2 = 25997 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11927, modularPower (11927 ^ 2) i 5456) % 11927 ^ 2 = 41565595 := by
      rw [show (11927 : ℕ) ^ 2 = 142253329 by decide]
      exact ModularSum142253329_5456_11927.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11927 25997 5456 41565595
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12893 + 6262 * 2 = 23869 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12893, modularPower (12893 ^ 2) i 8804) % 12893 ^ 2 = 15806818 := by
      rw [show (12893 : ℕ) ^ 2 = 166229449 by decide]
      exact ModularSum166229449_8804_12893.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12893 23869 8804 15806818
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15131 + 6262 * 1 = 20399 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15131, modularPower (15131 ^ 2) i 1214) % 15131 ^ 2 = 134923127 := by
      rw [show (15131 : ℕ) ^ 2 = 228947161 by decide]
      exact ModularSum228947161_1214_15131.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15131 20399 1214 134923127
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 16747 + 6262 * 1 = 18379 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16747, modularPower (16747 ^ 2) i 12416) % 16747 ^ 2 = 57994861 := by
      rw [show (16747 : ℕ) ^ 2 = 280462009 by decide]
      exact ModularSum280462009_12416_16747.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16747 18379 12416 57994861
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_310122577 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    310122577 ≤ q * r := by
  have hqlo : 10211 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10211 423970931 5190 5 307404869 310122577 primePairCandidates423970931
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage423970931 quartic_zero_three_prime_product_ge_307404869 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_310122577 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 310122577)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 310122577 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 310122577 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_310122577 hz

end OMA.A284760

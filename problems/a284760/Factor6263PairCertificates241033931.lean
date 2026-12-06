import Factor6263PairCertificates235297939
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [235297939, 241033931) with
-- screen_6263_prime_pairs.py 9803 241033931 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum129572689_4804_11383
import ModularSum131997121_874_11489
import ModularSum177715561_620_13331
import ModularSum181899169_10372_13487
import ModularSum189255049_3638_13757
import ModularSum189420169_3820_13763
import ModularSum207388801_4754_14401
import ModularSum214124689_13020_14633

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 235297939 241033931 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 235297939 241033931 primePairCandidates341644353 =
      [(11383, 1), (11489, 1), (13331, 1), (13487, 1), (13757, 1), (13763, 1), (14401, 1), (14633,
       1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 11383 + 6262 * 1 = 20693 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11383, modularPower (11383 ^ 2) i 4804) % 11383 ^ 2 = 104678068 := by
      rw [show (11383 : ℕ) ^ 2 = 129572689 by decide]
      exact ModularSum129572689_4804_11383.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11383 20693 4804 104678068
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 11489 + 6262 * 1 = 20731 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11489, modularPower (11489 ^ 2) i 874) % 11489 ^ 2 = 25333245 := by
      rw [show (11489 : ℕ) ^ 2 = 131997121 by decide]
      exact ModularSum131997121_874_11489.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11489 20731 874 25333245
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13331 + 6262 * 1 = 17921 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13331, modularPower (13331 ^ 2) i 620) % 13331 ^ 2 = 97889533 := by
      rw [show (13331 : ℕ) ^ 2 = 177715561 by decide]
      exact ModularSum177715561_620_13331.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13331 17921 620 97889533
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13487 + 6262 * 1 = 17749 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13487, modularPower (13487 ^ 2) i 10372) % 13487 ^ 2 = 22833491 := by
      rw [show (13487 : ℕ) ^ 2 = 181899169 by decide]
      exact ModularSum181899169_10372_13487.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13487 17749 10372 22833491
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13757 + 6262 * 1 = 17519 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13757, modularPower (13757 ^ 2) i 3638) % 13757 ^ 2 = 116686874 := by
      rw [show (13757 : ℕ) ^ 2 = 189255049 by decide]
      exact ModularSum189255049_3638_13757.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13757 17519 3638 116686874
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13763 + 6262 * 1 = 17419 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13763, modularPower (13763 ^ 2) i 3820) % 13763 ^ 2 = 167908600 := by
      rw [show (13763 : ℕ) ^ 2 = 189420169 by decide]
      exact ModularSum189420169_3820_13763.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13763 17419 3820 167908600
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14401 + 6262 * 1 = 16339 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14401, modularPower (14401 ^ 2) i 4754) % 14401 ^ 2 = 152693803 := by
      rw [show (14401 : ℕ) ^ 2 = 207388801 by decide]
      exact ModularSum207388801_4754_14401.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14401 16339 4754 152693803
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14633 + 6262 * 1 = 16433 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14633, modularPower (14633 ^ 2) i 13020) % 14633 ^ 2 = 169757433 := by
      rw [show (14633 : ℕ) ^ 2 = 214124689 by decide]
      exact ModularSum214124689_13020_14633.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14633 16433 13020 169757433
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_241033931 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    241033931 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 235297939 241033931 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_235297939 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_241033931 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 241033931)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 241033931 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 241033931 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_241033931 hz

end OMA.A284760

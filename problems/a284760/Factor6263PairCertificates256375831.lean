import Factor6263PairCertificates252900421
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [252900421, 256375831) with
-- screen_6263_prime_pairs.py 9803 256375831 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum103286569_6854_10163
import ModularSum120714169_8054_10987
import ModularSum134073241_7362_11579
import ModularSum158482921_344_12589
import ModularSum172318129_9478_13127
import ModularSum177608929_8162_13327
import ModularSum205836409_10996_14347

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 252900421 256375831 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 252900421 256375831 primePairCandidates341644353 =
      [(10163, 2), (10987, 2), (11579, 1), (12589, 1), (13127, 1), (13327, 1), (14347, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 10163 + 6262 * 2 = 25097 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10163, modularPower (10163 ^ 2) i 6854) % 10163 ^ 2 = 99282347 := by
      rw [show (10163 : ℕ) ^ 2 = 103286569 by decide]
      exact ModularSum103286569_6854_10163.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10163 25097 6854 99282347
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 10987 + 6262 * 2 = 23131 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10987, modularPower (10987 ^ 2) i 8054) % 10987 ^ 2 = 84116472 := by
      rw [show (10987 : ℕ) ^ 2 = 120714169 by decide]
      exact ModularSum120714169_8054_10987.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10987 23131 8054 84116472
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 11579 + 6262 * 1 = 22109 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11579, modularPower (11579 ^ 2) i 7362) % 11579 ^ 2 = 122216345 := by
      rw [show (11579 : ℕ) ^ 2 = 134073241 by decide]
      exact ModularSum134073241_7362_11579.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11579 22109 7362 122216345
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 12589 + 6262 * 1 = 20089 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12589, modularPower (12589 ^ 2) i 344) % 12589 ^ 2 = 62756165 := by
      rw [show (12589 : ℕ) ^ 2 = 158482921 by decide]
      exact ModularSum158482921_344_12589.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12589 20089 344 62756165
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13127 + 6262 * 1 = 19373 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13127, modularPower (13127 ^ 2) i 9478) % 13127 ^ 2 = 51129665 := by
      rw [show (13127 : ℕ) ^ 2 = 172318129 by decide]
      exact ModularSum172318129_9478_13127.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13127 19373 9478 51129665
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13327 + 6262 * 1 = 19219 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13327, modularPower (13327 ^ 2) i 8162) % 13327 ^ 2 = 54160928 := by
      rw [show (13327 : ℕ) ^ 2 = 177608929 by decide]
      exact ModularSum177608929_8162_13327.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13327 19219 8162 54160928
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14347 + 6262 * 1 = 17747 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14347, modularPower (14347 ^ 2) i 10996) % 14347 ^ 2 = 182006042 := by
      rw [show (14347 : ℕ) ^ 2 = 205836409 by decide]
      exact ModularSum205836409_10996_14347.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14347 17747 10996 182006042
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_256375831 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    256375831 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 252900421 256375831 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_252900421 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_256375831 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 256375831)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 256375831 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 256375831 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_256375831 hz

end OMA.A284760

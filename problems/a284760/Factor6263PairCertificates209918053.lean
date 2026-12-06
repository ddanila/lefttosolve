import Factor6263PairCertificates206179581
import Factor6263PairScreen272543587
import PrimeBatch9600
-- Generate modular sums for products in [206179581, 209918053) with
-- screen_6263_prime_pairs.py 9601 209918053 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum92756161_7436_9631
import ModularSum96098809_9394_9803
import ModularSum105863521_576_10289
import ModularSum128165041_2186_11321
import ModularSum144264121_8648_12011
import ModularSum167003929_5692_12923
import ModularSum187333969_7748_13687

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9601 206179581 209918053 primePairCandidates272543587) :
    let r := partnerAtLeast 9601 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9601 206179581 209918053 primePairCandidates272543587 =
      [(9631, 1), (9803, 1), (10289, 1), (11321, 1), (12011, 1), (12923, 1), (13687, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9601 9631 + 6262 * 1 = 21523 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9631, modularPower (9631 ^ 2) i 7436) % 9631 ^ 2 = 85407708 := by
      rw [show (9631 : ℕ) ^ 2 = 92756161 by decide]
      exact ModularSum92756161_7436_9631.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9631 21523 7436 85407708
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 9803 + 6262 * 1 = 21169 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9803, modularPower (9803 ^ 2) i 9394) % 9803 ^ 2 = 7391462 := by
      rw [show (9803 : ℕ) ^ 2 = 96098809 by decide]
      exact ModularSum96098809_9394_9803.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9803 21169 9394 7391462
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 10289 + 6262 * 1 = 20149 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10289, modularPower (10289 ^ 2) i 576) % 10289 ^ 2 = 1543350 := by
      rw [show (10289 : ℕ) ^ 2 = 105863521 by decide]
      exact ModularSum105863521_576_10289.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10289 20149 576 1543350
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 11321 + 6262 * 1 = 18523 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11321, modularPower (11321 ^ 2) i 2186) % 11321 ^ 2 = 29627057 := by
      rw [show (11321 : ℕ) ^ 2 = 128165041 by decide]
      exact ModularSum128165041_2186_11321.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11321 18523 2186 29627057
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12011 + 6262 * 1 = 17327 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12011, modularPower (12011 ^ 2) i 8648) % 12011 ^ 2 = 96100011 := by
      rw [show (12011 : ℕ) ^ 2 = 144264121 by decide]
      exact ModularSum144264121_8648_12011.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12011 17327 8648 96100011
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 12923 + 6262 * 1 = 16189 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12923, modularPower (12923 ^ 2) i 5692) % 12923 ^ 2 = 73027873 := by
      rw [show (12923 : ℕ) ^ 2 = 167003929 by decide]
      exact ModularSum167003929_5692_12923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12923 16189 5692 73027873
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9601 13687 + 6262 * 0 = 15289 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13687, modularPower (13687 ^ 2) i 7748) % 13687 ^ 2 = 184678691 := by
      rw [show (13687 : ℕ) ^ 2 = 187333969 by decide]
      exact ModularSum187333969_7748_13687.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13687 15289 7748 184678691
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_209918053 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    209918053 ≤ q * r := by
  have hqlo : 9601 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9601 272543587 3454 3 206179581 209918053 primePairCandidates272543587
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage272543587 quartic_zero_three_prime_product_ge_206179581 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_209918053 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 209918053)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 209918053 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 209918053 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_209918053 hz

end OMA.A284760

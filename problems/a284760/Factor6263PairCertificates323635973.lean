import Factor6263PairCertificates321375391
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [321375391, 323635973) with
-- screen_6263_prime_pairs.py 10427 323635973 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum108764041_10012_10429
import ModularSum110859841_9956_10529
import ModularSum123899161_2866_11131
import ModularSum147889921_2008_12161
import ModularSum269649241_14290_16421

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 321375391 323635973 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 321375391 323635973 primePairCandidates500485573 =
      [(10429, 3), (10529, 3), (11131, 2), (12161, 2), (16421, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10429 + 6262 * 3 = 30881 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10429, modularPower (10429 ^ 2) i 10012) % 10429 ^ 2 = 97156564 := by
      rw [show (10429 : ℕ) ^ 2 = 108764041 by decide]
      exact ModularSum108764041_10012_10429.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10429 30881 10012 97156564
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10529 + 6262 * 3 = 30577 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10529, modularPower (10529 ^ 2) i 9956) % 10529 ^ 2 = 52866109 := by
      rw [show (10529 : ℕ) ^ 2 = 110859841 by decide]
      exact ModularSum110859841_9956_10529.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10529 30577 9956 52866109
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11131 + 6262 * 2 = 29033 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11131, modularPower (11131 ^ 2) i 2866) % 11131 ^ 2 = 98965721 := by
      rw [show (11131 : ℕ) ^ 2 = 123899161 by decide]
      exact ModularSum123899161_2866_11131.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11131 29033 2866 98965721
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12161 + 6262 * 2 = 26557 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12161, modularPower (12161 ^ 2) i 2008) % 12161 ^ 2 = 67347618 := by
      rw [show (12161 : ℕ) ^ 2 = 147889921 by decide]
      exact ModularSum147889921_2008_12161.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12161 26557 2008 67347618
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16421 + 6262 * 1 = 19571 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16421, modularPower (16421 ^ 2) i 14290) % 16421 ^ 2 = 257612648 := by
      rw [show (16421 : ℕ) ^ 2 = 269649241 by decide]
      exact ModularSum269649241_14290_16421.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16421 19571 14290 257612648
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_323635973 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    323635973 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 321375391 323635973 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_321375391 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_323635973 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 323635973)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 323635973 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 323635973 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_323635973 hz

end OMA.A284760

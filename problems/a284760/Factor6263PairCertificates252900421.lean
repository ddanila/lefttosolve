import Factor6263PairCertificates252305531
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [252305531, 252900421) with
-- screen_6263_prime_pairs.py 9803 252900421 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum117787609_8874_10853
import ModularSum194072761_2596_13931
import ModularSum200307409_5370_14153

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 252305531 252900421 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 252305531 252900421 primePairCandidates341644353 =
      [(10853, 2), (13931, 1), (14153, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 10853 + 6262 * 2 = 23251 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10853, modularPower (10853 ^ 2) i 8874) % 10853 ^ 2 = 81690531 := by
      rw [show (10853 : ℕ) ^ 2 = 117787609 by decide]
      exact ModularSum117787609_8874_10853.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10853 23251 8874 81690531
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13931 + 6262 * 1 = 18143 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13931, modularPower (13931 ^ 2) i 2596) % 13931 ^ 2 = 132497741 := by
      rw [show (13931 : ℕ) ^ 2 = 194072761 by decide]
      exact ModularSum194072761_2596_13931.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13931 18143 2596 132497741
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14153 + 6262 * 1 = 17827 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14153, modularPower (14153 ^ 2) i 5370) % 14153 ^ 2 = 172765671 := by
      rw [show (14153 : ℕ) ^ 2 = 200307409 by decide]
      exact ModularSum200307409_5370_14153.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14153 17827 5370 172765671
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_252900421 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    252900421 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 252305531 252900421 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_252305531 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_252900421 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 252900421)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 252900421 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 252900421 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_252900421 hz

end OMA.A284760

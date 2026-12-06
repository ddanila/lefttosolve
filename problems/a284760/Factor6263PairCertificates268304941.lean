import Factor6263PairCertificates266244743
import Factor6263PairScreen423970931
import PrimeBatch10200
-- Generate modular sums for products in [266244743, 268304941) with
-- screen_6263_prime_pairs.py 10211 268304941 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum161213809_10376_12697
import ModularSum209641441_12134_14479
import ModularSum227315929_778_15077

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10211 266244743 268304941 primePairCandidates423970931) :
    let r := partnerAtLeast 10211 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10211 266244743 268304941 primePairCandidates423970931 =
      [(12697, 1), (14479, 1), (15077, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10211 12697 + 6262 * 1 = 21013 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12697, modularPower (12697 ^ 2) i 10376) % 12697 ^ 2 = 35234175 := by
      rw [show (12697 : ℕ) ^ 2 = 161213809 by decide]
      exact ModularSum161213809_10376_12697.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12697 21013 10376 35234175
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14479 + 6262 * 1 = 18493 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14479, modularPower (14479 ^ 2) i 12134) % 14479 ^ 2 = 117250942 := by
      rw [show (14479 : ℕ) ^ 2 = 209641441 by decide]
      exact ModularSum209641441_12134_14479.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14479 18493 12134 117250942
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15077 + 6262 * 1 = 17659 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15077, modularPower (15077 ^ 2) i 778) % 15077 ^ 2 = 133084679 := by
      rw [show (15077 : ℕ) ^ 2 = 227315929 by decide]
      exact ModularSum227315929_778_15077.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15077 17659 778 133084679
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_268304941 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    268304941 ≤ q * r := by
  have hqlo : 10211 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10211 423970931 5190 5 266244743 268304941 primePairCandidates423970931
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage423970931 quartic_zero_three_prime_product_ge_266244743 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_268304941 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 268304941)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 268304941 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 268304941 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_268304941 hz

end OMA.A284760

import Factor6263PairCertificates310122577
import Factor6263PairScreen423970931
import PrimeBatch10200
-- Generate modular sums for products in [310122577, 313767061) with
-- screen_6263_prime_pairs.py 10211 313767061 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum104919049_5782_10243
import ModularSum131997121_11236_11489
import ModularSum143017681_9932_11959
import ModularSum200024449_5950_14143

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10211 310122577 313767061 primePairCandidates423970931) :
    let r := partnerAtLeast 10211 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10211 310122577 313767061 primePairCandidates423970931 =
      [(10243, 3), (11489, 2), (11959, 2), (14143, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10211 10243 + 6262 * 3 = 30323 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10243, modularPower (10243 ^ 2) i 5782) % 10243 ^ 2 = 66999463 := by
      rw [show (10243 : ℕ) ^ 2 = 104919049 by decide]
      exact ModularSum104919049_5782_10243.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10243 30323 5782 66999463
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11489 + 6262 * 2 = 26993 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11489, modularPower (11489 ^ 2) i 11236) % 11489 ^ 2 = 19083229 := by
      rw [show (11489 : ℕ) ^ 2 = 131997121 by decide]
      exact ModularSum131997121_11236_11489.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11489 26993 11236 19083229
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11959 + 6262 * 2 = 25951 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11959, modularPower (11959 ^ 2) i 9932) % 11959 ^ 2 = 137325197 := by
      rw [show (11959 : ℕ) ^ 2 = 143017681 by decide]
      exact ModularSum143017681_9932_11959.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11959 25951 9932 137325197
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14143 + 6262 * 1 = 22037 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14143, modularPower (14143 ^ 2) i 5950) % 14143 ^ 2 = 186235024 := by
      rw [show (14143 : ℕ) ^ 2 = 200024449 by decide]
      exact ModularSum200024449_5950_14143.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14143 22037 5950 186235024
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_313767061 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    313767061 ≤ q * r := by
  have hqlo : 10211 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10211 423970931 5190 5 310122577 313767061 primePairCandidates423970931
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage423970931 quartic_zero_three_prime_product_ge_310122577 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_313767061 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 313767061)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 313767061 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 313767061 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_313767061 hz

end OMA.A284760

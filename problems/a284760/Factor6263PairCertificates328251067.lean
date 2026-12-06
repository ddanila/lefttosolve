import Factor6263PairCertificates324794443
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [324794443, 328251067) with
-- screen_6263_prime_pairs.py 10427 328251067 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum126315121_3092_11239
import ModularSum142157929_6560_11923
import ModularSum297804049_9998_17257
import ModularSum301960129_13328_17377

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 324794443 328251067 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 324794443 328251067 primePairCandidates500485573 =
      [(11239, 2), (11923, 2), (17257, 1), (17377, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 11239 + 6262 * 2 = 29173 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11239, modularPower (11239 ^ 2) i 3092) % 11239 ^ 2 = 116121348 := by
      rw [show (11239 : ℕ) ^ 2 = 126315121 by decide]
      exact ModularSum126315121_3092_11239.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11239 29173 3092 116121348
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11923 + 6262 * 2 = 27241 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11923, modularPower (11923 ^ 2) i 6560) % 11923 ^ 2 = 114830413 := by
      rw [show (11923 : ℕ) ^ 2 = 142157929 by decide]
      exact ModularSum142157929_6560_11923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11923 27241 6560 114830413
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17257 + 6262 * 1 = 18919 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17257, modularPower (17257 ^ 2) i 9998) % 17257 ^ 2 = 131101429 := by
      rw [show (17257 : ℕ) ^ 2 = 297804049 by decide]
      exact ModularSum297804049_9998_17257.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17257 18919 9998 131101429
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17377 + 6262 * 1 = 18757 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17377, modularPower (17377 ^ 2) i 13328) % 17377 ^ 2 = 116842948 := by
      rw [show (17377 : ℕ) ^ 2 = 301960129 by decide]
      exact ModularSum301960129_13328_17377.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17377 18757 13328 116842948
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_328251067 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    328251067 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 324794443 328251067 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_324794443 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_328251067 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 328251067)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 328251067 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 328251067 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_328251067 hz

end OMA.A284760

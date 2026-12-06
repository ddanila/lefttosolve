import Factor6263PairCertificates264397453
import Factor6263PairScreen423970931
import PrimeBatch10200
-- Generate modular sums for products in [264397453, 266244743) with
-- screen_6263_prime_pairs.py 10211 266244743 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10211 264397453 266244743 primePairCandidates423970931) :
    let r := partnerAtLeast 10211 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10211 264397453 266244743 primePairCandidates423970931 =
      [] := by decide +kernel
  rw [hc] at hm
  simp at hm

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_266244743 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    266244743 ≤ q * r := by
  have hqlo : 10211 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10211 423970931 5190 5 264397453 266244743 primePairCandidates423970931
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage423970931 quartic_zero_three_prime_product_ge_264397453 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_266244743 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 266244743)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 266244743 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 266244743 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_266244743 hz

end OMA.A284760

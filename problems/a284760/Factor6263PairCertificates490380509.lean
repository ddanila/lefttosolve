import Factor6263PairCertificates487856923
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [487856923, 490380509) with
-- screen_6263_prime_pairs.py 10831 490380509 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum127667401_11216_11299

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 487856923 490380509 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 487856923 490380509 primePairCandidates592076615 =
      [(11299, 5)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 11299 + 6262 * 5 = 43177 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11299, modularPower (11299 ^ 2) i 11216) % 11299 ^ 2 = 29637277 := by
      rw [show (11299 : ℕ) ^ 2 = 127667401 by decide]
      exact ModularSum127667401_11216_11299.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11299 43177 11216 29637277
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_490380509 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    490380509 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 487856923 490380509 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_487856923 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_490380509 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 490380509)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 490380509 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 490380509 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_490380509 hz

end OMA.A284760

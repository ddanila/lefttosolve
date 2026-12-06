import Factor6263PairCertificates496517269
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [496517269, 499472933) with
-- screen_6263_prime_pairs.py 10831 499472933 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum160250281_3522_12659
import ModularSum222695929_6464_14923
import ModularSum229492201_12372_15149
import ModularSum381850681_2804_19541

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 496517269 499472933 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 496517269 499472933 primePairCandidates592076615 =
      [(12659, 4), (14923, 3), (15149, 3), (19541, 2)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 12659 + 6262 * 4 = 39359 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12659, modularPower (12659 ^ 2) i 3522) % 12659 ^ 2 = 97107189 := by
      rw [show (12659 : ℕ) ^ 2 = 160250281 by decide]
      exact ModularSum160250281_3522_12659.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12659 39359 3522 97107189
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14923 + 6262 * 3 = 33457 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14923, modularPower (14923 ^ 2) i 6464) % 14923 ^ 2 = 46828374 := by
      rw [show (14923 : ℕ) ^ 2 = 222695929 by decide]
      exact ModularSum222695929_6464_14923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14923 33457 6464 46828374
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15149 + 6262 * 3 = 32869 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15149, modularPower (15149 ^ 2) i 12372) % 15149 ^ 2 = 178970286 := by
      rw [show (15149 : ℕ) ^ 2 = 229492201 by decide]
      exact ModularSum229492201_12372_15149.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15149 32869 12372 178970286
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19541 + 6262 * 2 = 25409 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19541, modularPower (19541 ^ 2) i 2804) % 19541 ^ 2 = 310858228 := by
      rw [show (19541 : ℕ) ^ 2 = 381850681 by decide]
      exact ModularSum381850681_2804_19541.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19541 25409 2804 310858228
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_499472933 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    499472933 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 496517269 499472933 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_496517269 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_499472933 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 499472933)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 499472933 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 499472933 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_499472933 hz

end OMA.A284760

import Factor6263PairCertificates256375831
import Factor6263PairScreen341644353
import PrimeBatch9800
-- Generate modular sums for products in [256375831, 259569451) with
-- screen_6263_prime_pairs.py 9803 259569451 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum115111441_9152_10729
import ModularSum118875409_10480_10903
import ModularSum131583841_5890_11471
import ModularSum159693769_1604_12637
import ModularSum191241241_9866_13829
import ModularSum202236841_10160_14221
import ModularSum226833721_14434_15061
import ModularSum253541929_9538_15923

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 9803 256375831 259569451 primePairCandidates341644353) :
    let r := partnerAtLeast 9803 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 9803 256375831 259569451 primePairCandidates341644353 =
      [(10729, 2), (10903, 2), (11471, 2), (12637, 1), (13829, 1), (14221, 1), (15061, 1), (15923,
       1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9803 10729 + 6262 * 2 = 24181 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10729, modularPower (10729 ^ 2) i 9152) % 10729 ^ 2 = 62474967 := by
      rw [show (10729 : ℕ) ^ 2 = 115111441 by decide]
      exact ModularSum115111441_9152_10729.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10729 24181 9152 62474967
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 10903 + 6262 * 2 = 23663 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10903, modularPower (10903 ^ 2) i 10480) % 10903 ^ 2 = 96208072 := by
      rw [show (10903 : ℕ) ^ 2 = 118875409 by decide]
      exact ModularSum118875409_10480_10903.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10903 23663 10480 96208072
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 11471 + 6262 * 2 = 22571 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11471, modularPower (11471 ^ 2) i 5890) % 11471 ^ 2 = 98294999 := by
      rw [show (11471 : ℕ) ^ 2 = 131583841 by decide]
      exact ModularSum131583841_5890_11471.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11471 22571 5890 98294999
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 12637 + 6262 * 1 = 20533 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12637, modularPower (12637 ^ 2) i 1604) % 12637 ^ 2 = 93185238 := by
      rw [show (12637 : ℕ) ^ 2 = 159693769 by decide]
      exact ModularSum159693769_1604_12637.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12637 20533 1604 93185238
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 13829 + 6262 * 1 = 18539 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13829, modularPower (13829 ^ 2) i 9866) % 13829 ^ 2 = 138469777 := by
      rw [show (13829 : ℕ) ^ 2 = 191241241 by decide]
      exact ModularSum191241241_9866_13829.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13829 18539 9866 138469777
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 14221 + 6262 * 1 = 18061 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14221, modularPower (14221 ^ 2) i 10160) % 14221 ^ 2 = 85411326 := by
      rw [show (14221 : ℕ) ^ 2 = 202236841 by decide]
      exact ModularSum202236841_10160_14221.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14221 18061 10160 85411326
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 15061 + 6262 * 1 = 17099 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15061, modularPower (15061 ^ 2) i 14434) % 15061 ^ 2 = 153667383 := by
      rw [show (15061 : ℕ) ^ 2 = 226833721 by decide]
      exact ModularSum226833721_14434_15061.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15061 17099 14434 153667383
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9803 15923 + 6262 * 1 = 16193 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15923, modularPower (15923 ^ 2) i 9538) % 15923 ^ 2 = 223925149 := by
      rw [show (15923 : ℕ) ^ 2 = 253541929 by decide]
      exact ModularSum253541929_9538_15923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15923 16193 9538 223925149
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_259569451 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    259569451 ≤ q * r := by
  have hqlo : 9803 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    9803 341644353 4341 4 256375831 259569451 primePairCandidates341644353
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage341644353 quartic_zero_three_prime_product_ge_256375831 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_259569451 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 259569451)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 259569451 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 259569451 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_259569451 hz

end OMA.A284760

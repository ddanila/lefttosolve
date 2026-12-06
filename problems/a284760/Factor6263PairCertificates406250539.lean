import Factor6263PairCertificates404396987
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [404396987, 406250539) with
-- screen_6263_prime_pairs.py 10427 406250539 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum112381201_9904_10601
import ModularSum116014441_9596_10771
import ModularSum119880601_4492_10949
import ModularSum121594729_7890_11027
import ModularSum261889489_9982_16183
import ModularSum280864081_7276_16759
import ModularSum323172529_9806_17977

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 404396987 406250539 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 404396987 406250539 primePairCandidates500485573 =
      [(10601, 4), (10771, 4), (10949, 4), (11027, 4), (16183, 2), (16759, 2), (17977, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10601 + 6262 * 4 = 38189 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10601, modularPower (10601 ^ 2) i 9904) % 10601 ^ 2 = 25453001 := by
      rw [show (10601 : ℕ) ^ 2 = 112381201 by decide]
      exact ModularSum112381201_9904_10601.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10601 38189 9904 25453001
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10771 + 6262 * 4 = 37663 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10771, modularPower (10771 ^ 2) i 9596) % 10771 ^ 2 = 37138408 := by
      rw [show (10771 : ℕ) ^ 2 = 116014441 by decide]
      exact ModularSum116014441_9596_10771.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10771 37663 9596 37138408
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10949 + 6262 * 4 = 37061 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10949, modularPower (10949 ^ 2) i 4492) % 10949 ^ 2 = 47858079 := by
      rw [show (10949 : ℕ) ^ 2 = 119880601 by decide]
      exact ModularSum119880601_4492_10949.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10949 37061 4492 47858079
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11027 + 6262 * 4 = 36683 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11027, modularPower (11027 ^ 2) i 7890) % 11027 ^ 2 = 35606183 := by
      rw [show (11027 : ℕ) ^ 2 = 121594729 by decide]
      exact ModularSum121594729_7890_11027.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11027 36683 7890 35606183
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16183 + 6262 * 2 = 24989 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16183, modularPower (16183 ^ 2) i 9982) % 16183 ^ 2 = 97761503 := by
      rw [show (16183 : ℕ) ^ 2 = 261889489 by decide]
      exact ModularSum261889489_9982_16183.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16183 24989 9982 97761503
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16759 + 6262 * 2 = 24203 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16759, modularPower (16759 ^ 2) i 7276) % 16759 ^ 2 = 116743194 := by
      rw [show (16759 : ℕ) ^ 2 = 280864081 by decide]
      exact ModularSum280864081_7276_16759.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16759 24203 7276 116743194
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17977 + 6262 * 1 = 22567 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17977, modularPower (17977 ^ 2) i 9806) % 17977 ^ 2 = 264064153 := by
      rw [show (17977 : ℕ) ^ 2 = 323172529 by decide]
      exact ModularSum323172529_9806_17977.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17977 22567 9806 264064153
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_406250539 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    406250539 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 404396987 406250539 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_404396987 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_406250539 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 406250539)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 406250539 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 406250539 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_406250539 hz

end OMA.A284760

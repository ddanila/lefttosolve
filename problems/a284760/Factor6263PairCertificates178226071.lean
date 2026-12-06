import Factor6263PairCertificates173003563
-- Generate modular sums for products in [173003563, 178226071) with
-- screen_6263_prime_pairs.py 9403 178226071 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum94497841_1370_9721
import ModularSum96687889_7100_9833
import ModularSum117310561_2186_10831
import ModularSum142157929_3586_11923
import ModularSum152004241_4292_12329
import ModularSum157577809_872_12553

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 173003563 178226071) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 173003563 178226071 =
      [(9721, 1), (9833, 1), (10831, 1), (11923, 0), (12329, 0), (12553, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9721 + 6262 * 1 = 17851 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9721, modularPower (9721 ^ 2) i 1370) % 9721 ^ 2 = 89481805 := by
      rw [show (9721 : ℕ) ^ 2 = 94497841 by decide]
      exact ModularSum94497841_1370_9721.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9721 17851 1370 89481805
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9833 + 6262 * 1 = 18089 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9833, modularPower (9833 ^ 2) i 7100) % 9833 ^ 2 = 40275968 := by
      rw [show (9833 : ℕ) ^ 2 = 96687889 by decide]
      exact ModularSum96687889_7100_9833.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9833 18089 7100 40275968
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10831 + 6262 * 1 = 15973 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10831, modularPower (10831 ^ 2) i 2186) % 10831 ^ 2 = 66545664 := by
      rw [show (10831 : ℕ) ^ 2 = 117310561 by decide]
      exact ModularSum117310561_2186_10831.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10831 15973 2186 66545664
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11923 + 6262 * 0 = 14717 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11923, modularPower (11923 ^ 2) i 3586) % 11923 ^ 2 = 41492040 := by
      rw [show (11923 : ℕ) ^ 2 = 142157929 by decide]
      exact ModularSum142157929_3586_11923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11923 14717 3586 41492040
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12329 + 6262 * 0 = 14177 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12329, modularPower (12329 ^ 2) i 4292) % 12329 ^ 2 = 66847838 := by
      rw [show (12329 : ℕ) ^ 2 = 152004241 by decide]
      exact ModularSum152004241_4292_12329.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12329 14177 4292 66847838
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12553 + 6262 * 0 = 13933 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12553, modularPower (12553 ^ 2) i 872) % 12553 ^ 2 = 45203353 := by
      rw [show (12553 : ℕ) ^ 2 = 157577809 by decide]
      exact ModularSum157577809_872_12553.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12553 13933 872 45203353
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_178226071 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    178226071 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 173003563 178226071 (by decide)
    quartic_zero_three_prime_product_ge_173003563 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_178226071 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 178226071)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 178226071 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 178226071 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_178226071 hz

end OMA.A284760

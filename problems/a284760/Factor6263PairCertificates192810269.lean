import Factor6263PairCertificates188182651
-- Generate modular sums for products in [188182651, 192810269) with
-- screen_6263_prime_pairs.py 9403 192810269 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum95667961_6514_9781
import ModularSum99460729_2764_9973
import ModularSum102799321_178_10139
import ModularSum118875409_6068_10903
import ModularSum140161921_1178_11839
import ModularSum146434201_3010_12101

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 188182651 192810269) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 188182651 192810269 =
      [(9781, 1), (9973, 1), (10139, 1), (10903, 1), (11839, 1), (12101, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 9781 + 6262 * 1 = 19319 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9781, modularPower (9781 ^ 2) i 6514) % 9781 ^ 2 = 17018940 := by
      rw [show (9781 : ℕ) ^ 2 = 95667961 by decide]
      exact ModularSum95667961_6514_9781.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9781 19319 6514 17018940
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 9973 + 6262 * 1 = 19013 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9973, modularPower (9973 ^ 2) i 2764) % 9973 ^ 2 = 87263750 := by
      rw [show (9973 : ℕ) ^ 2 = 99460729 by decide]
      exact ModularSum99460729_2764_9973.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9973 19013 2764 87263750
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10139 + 6262 * 1 = 18803 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10139, modularPower (10139 ^ 2) i 178) % 10139 ^ 2 = 91291556 := by
      rw [show (10139 : ℕ) ^ 2 = 102799321 by decide]
      exact ModularSum102799321_178_10139.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10139 18803 178 91291556
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10903 + 6262 * 1 = 17401 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10903, modularPower (10903 ^ 2) i 6068) % 10903 ^ 2 = 73202742 := by
      rw [show (10903 : ℕ) ^ 2 = 118875409 by decide]
      exact ModularSum118875409_6068_10903.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10903 17401 6068 73202742
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11839 + 6262 * 1 = 16057 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11839, modularPower (11839 ^ 2) i 1178) % 11839 ^ 2 = 49309435 := by
      rw [show (11839 : ℕ) ^ 2 = 140161921 by decide]
      exact ModularSum140161921_1178_11839.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11839 16057 1178 49309435
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12101 + 6262 * 0 = 15551 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12101, modularPower (12101 ^ 2) i 3010) % 12101 ^ 2 = 34935587 := by
      rw [show (12101 : ℕ) ^ 2 = 146434201 by decide]
      exact ModularSum146434201_3010_12101.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12101 15551 3010 34935587
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_192810269 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    192810269 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 188182651 192810269 (by decide)
    quartic_zero_three_prime_product_ge_188182651 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_192810269 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 192810269)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 192810269 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 192810269 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_192810269 hz

end OMA.A284760

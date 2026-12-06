import Factor6263PairCertificates183191837
-- Generate modular sums for products in [183191837, 188182651) with
-- screen_6263_prime_pairs.py 9403 188182651 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum104509729_7598_10223
import ModularSum109767529_1600_10477
import ModularSum109977169_4950_10487
import ModularSum122567041_7588_11071
import ModularSum126315121_6520_11239
import ModularSum126810121_6604_11261
import ModularSum143544361_5480_11981
import ModularSum160098409_8218_12653
import ModularSum164891281_3730_12841
import ModularSum170276401_4132_13049

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ primePairCandidatesBetween 183191837 188182651) :
    let r := partnerAtLeast 9403 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : primePairCandidatesBetween 183191837 188182651 =
      [(10223, 1), (10477, 1), (10487, 1), (11071, 1), (11239, 1), (11261, 1), (11981, 0), (12653,
       0), (12841, 0), (13049, 0)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 9403 10223 + 6262 * 1 = 18077 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10223, modularPower (10223 ^ 2) i 7598) % 10223 ^ 2 = 93652903 := by
      rw [show (10223 : ℕ) ^ 2 = 104509729 by decide]
      exact ModularSum104509729_7598_10223.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10223 18077 7598 93652903
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10477 + 6262 * 1 = 17729 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10477, modularPower (10477 ^ 2) i 1600) % 10477 ^ 2 = 12090458 := by
      rw [show (10477 : ℕ) ^ 2 = 109767529 by decide]
      exact ModularSum109767529_1600_10477.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10477 17729 1600 12090458
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 10487 + 6262 * 1 = 17939 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10487, modularPower (10487 ^ 2) i 4950) % 10487 ^ 2 = 55958632 := by
      rw [show (10487 : ℕ) ^ 2 = 109977169 by decide]
      exact ModularSum109977169_4950_10487.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10487 17939 4950 55958632
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11071 + 6262 * 1 = 16547 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11071, modularPower (11071 ^ 2) i 7588) % 11071 ^ 2 = 13229845 := by
      rw [show (11071 : ℕ) ^ 2 = 122567041 by decide]
      exact ModularSum122567041_7588_11071.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11071 16547 7588 13229845
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11239 + 6262 * 1 = 16649 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11239, modularPower (11239 ^ 2) i 6520) % 11239 ^ 2 = 5237374 := by
      rw [show (11239 : ℕ) ^ 2 = 126315121 by decide]
      exact ModularSum126315121_6520_11239.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11239 16649 6520 5237374
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11261 + 6262 * 1 = 16349 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11261, modularPower (11261 ^ 2) i 6604) % 11261 ^ 2 = 25337250 := by
      rw [show (11261 : ℕ) ^ 2 = 126810121 by decide]
      exact ModularSum126810121_6604_11261.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11261 16349 6604 25337250
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 11981 + 6262 * 0 = 15401 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11981, modularPower (11981 ^ 2) i 5480) % 11981 ^ 2 = 141303914 := by
      rw [show (11981 : ℕ) ^ 2 = 143544361 by decide]
      exact ModularSum143544361_5480_11981.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11981 15401 5480 141303914
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12653 + 6262 * 0 = 14831 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12653, modularPower (12653 ^ 2) i 8218) % 12653 ^ 2 = 121025945 := by
      rw [show (12653 : ℕ) ^ 2 = 160098409 by decide]
      exact ModularSum160098409_8218_12653.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12653 14831 8218 121025945
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 12841 + 6262 * 0 = 14411 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12841, modularPower (12841 ^ 2) i 3730) % 12841 ^ 2 = 44930659 := by
      rw [show (12841 : ℕ) ^ 2 = 164891281 by decide]
      exact ModularSum164891281_3730_12841.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12841 14411 3730 44930659
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 9403 13049 + 6262 * 0 = 14057 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13049, modularPower (13049 ^ 2) i 4132) % 13049 ^ 2 = 144804753 := by
      rw [show (13049 : ℕ) ^ 2 = 170276401 by decide]
      exact ModularSum170276401_4132_13049.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13049 14057 4132 144804753
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_188182651 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    188182651 ≤ q * r :=
  quartic_zero_three_prime_product_ge_of_slot_interval 183191837 188182651 (by decide)
    quartic_zero_three_prime_product_ge_183191837 candidatesExcluded q r hq hr hqr hqne hrne hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_188182651 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 188182651)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 188182651 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 188182651 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_188182651 hz

end OMA.A284760

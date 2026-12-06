import Factor6263PairCertificates499472933
import Factor6263PairScreen672272297
import PrimeBatch11000
-- Generate modular sums for products in [499472933, 511771501) with
-- screen_6263_prime_pairs.py 11003 511771501 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum121066009_2338_11003
import ModularSum124835929_10304_11173
import ModularSum129800449_4334_11393
import ModularSum129937201_932_11399
import ModularSum135326689_10012_11633
import ModularSum137334961_5270_11719
import ModularSum141538609_6166_11897
import ModularSum141681409_1310_11903
import ModularSum142874209_2120_11953
import ModularSum145033849_598_12043
import ModularSum152448409_6172_12347
import ModularSum159037321_10624_12611
import ModularSum161213809_566_12697
import ModularSum166900561_11942_12919
import ModularSum188320729_7684_13723
import ModularSum193237801_10510_13901
import ModularSum193404649_9486_13907
import ModularSum214827649_13700_14657
import ModularSum231009601_12184_15199
import ModularSum263380441_2246_16229
import ModularSum272019049_992_16493
import ModularSum293676769_13022_17137
import ModularSum302516449_316_17393
import ModularSum321233929_7916_17923
import ModularSum327501409_13064_18097
import ModularSum333172009_3958_18253
import ModularSum346592689_12248_18617
import ModularSum359974729_62_18973
import ModularSum369831361_14326_19231
import ModularSum384512881_10996_19609
import ModularSum408080401_8538_20201
import ModularSum415711321_15004_20389
import ModularSum429276961_10072_20719
import ModularSum462981289_6830_21517
import ModularSum467121769_7916_21613
import ModularSum486246601_18656_22051
import ModularSum497423809_20074_22303

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 11003 499472933 511771501 primePairCandidates672272297) :
    let r := partnerAtLeast 11003 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 11003 499472933 511771501 primePairCandidates672272297 =
      [(11003, 5), (11173, 5), (11393, 5), (11399, 5), (11633, 5), (11719, 5), (11897, 4), (11903,
       5), (11953, 5), (12043, 4), (12347, 4), (12611, 4), (12697, 4), (12919, 4), (13723, 4),
       (13901, 4), (13907, 4), (14657, 3), (15199, 3), (16229, 3), (16493, 3), (17137, 2), (17393,
       2), (17923, 2), (18097, 2), (18253, 2), (18617, 2), (18973, 2), (19231, 2), (19609, 2),
       (20201, 2), (20389, 2), (20719, 2), (21517, 2), (21613, 1), (22051, 1), (22303, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 11003 11003 + 6262 * 5 = 45491 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11003, modularPower (11003 ^ 2) i 2338) % 11003 ^ 2 = 18914157 := by
      rw [show (11003 : ℕ) ^ 2 = 121066009 by decide]
      exact ModularSum121066009_2338_11003.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11003 45491 2338 18914157
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11173 + 6262 * 5 = 44893 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11173, modularPower (11173 ^ 2) i 10304) % 11173 ^ 2 = 120489632 := by
      rw [show (11173 : ℕ) ^ 2 = 124835929 by decide]
      exact ModularSum124835929_10304_11173.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11173 44893 10304 120489632
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11393 + 6262 * 5 = 44119 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11393, modularPower (11393 ^ 2) i 4334) % 11393 ^ 2 = 41698380 := by
      rw [show (11393 : ℕ) ^ 2 = 129800449 by decide]
      exact ModularSum129800449_4334_11393.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11393 44119 4334 41698380
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11399 + 6262 * 5 = 44371 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11399, modularPower (11399 ^ 2) i 932) % 11399 ^ 2 = 14704710 := by
      rw [show (11399 : ℕ) ^ 2 = 129937201 by decide]
      exact ModularSum129937201_932_11399.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11399 44371 932 14704710
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11633 + 6262 * 5 = 43753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11633, modularPower (11633 ^ 2) i 10012) % 11633 ^ 2 = 33863663 := by
      rw [show (11633 : ℕ) ^ 2 = 135326689 by decide]
      exact ModularSum135326689_10012_11633.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11633 43753 10012 33863663
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11719 + 6262 * 5 = 43651 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11719, modularPower (11719 ^ 2) i 5270) % 11719 ^ 2 = 14637031 := by
      rw [show (11719 : ℕ) ^ 2 = 137334961 by decide]
      exact ModularSum137334961_5270_11719.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11719 43651 5270 14637031
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11897 + 6262 * 4 = 42071 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11897, modularPower (11897 ^ 2) i 6166) % 11897 ^ 2 = 118006343 := by
      rw [show (11897 : ℕ) ^ 2 = 141538609 by decide]
      exact ModularSum141538609_6166_11897.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11897 42071 6166 118006343
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11903 + 6262 * 5 = 42901 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11903, modularPower (11903 ^ 2) i 1310) % 11903 ^ 2 = 90474703 := by
      rw [show (11903 : ℕ) ^ 2 = 141681409 by decide]
      exact ModularSum141681409_1310_11903.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11903 42901 1310 90474703
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 11953 + 6262 * 5 = 42589 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11953, modularPower (11953 ^ 2) i 2120) % 11953 ^ 2 = 75770067 := by
      rw [show (11953 : ℕ) ^ 2 = 142874209 by decide]
      exact ModularSum142874209_2120_11953.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11953 42589 2120 75770067
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12043 + 6262 * 4 = 41627 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12043, modularPower (12043 ^ 2) i 598) % 12043 ^ 2 = 28252878 := by
      rw [show (12043 : ℕ) ^ 2 = 145033849 by decide]
      exact ModularSum145033849_598_12043.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12043 41627 598 28252878
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12347 + 6262 * 4 = 40879 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12347, modularPower (12347 ^ 2) i 6172) % 12347 ^ 2 = 101986220 := by
      rw [show (12347 : ℕ) ^ 2 = 152448409 by decide]
      exact ModularSum152448409_6172_12347.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12347 40879 6172 101986220
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12611 + 6262 * 4 = 40129 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12611, modularPower (12611 ^ 2) i 10624) % 12611 ^ 2 = 141810695 := by
      rw [show (12611 : ℕ) ^ 2 = 159037321 by decide]
      exact ModularSum159037321_10624_12611.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12611 40129 10624 141810695
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12697 + 6262 * 4 = 39799 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12697, modularPower (12697 ^ 2) i 566) % 12697 ^ 2 = 140047910 := by
      rw [show (12697 : ℕ) ^ 2 = 161213809 by decide]
      exact ModularSum161213809_566_12697.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12697 39799 566 140047910
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 12919 + 6262 * 4 = 39451 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12919, modularPower (12919 ^ 2) i 11942) % 12919 ^ 2 = 134615980 := by
      rw [show (12919 : ℕ) ^ 2 = 166900561 by decide]
      exact ModularSum166900561_11942_12919.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12919 39451 11942 134615980
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13723 + 6262 * 4 = 36713 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13723, modularPower (13723 ^ 2) i 7684) % 13723 ^ 2 = 39192888 := by
      rw [show (13723 : ℕ) ^ 2 = 188320729 by decide]
      exact ModularSum188320729_7684_13723.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13723 36713 7684 39192888
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13901 + 6262 * 4 = 36151 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13901, modularPower (13901 ^ 2) i 10510) % 13901 ^ 2 = 11704642 := by
      rw [show (13901 : ℕ) ^ 2 = 193237801 by decide]
      exact ModularSum193237801_10510_13901.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13901 36151 10510 11704642
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 13907 + 6262 * 4 = 36293 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13907, modularPower (13907 ^ 2) i 9486) % 13907 ^ 2 = 86584982 := by
      rw [show (13907 : ℕ) ^ 2 = 193404649 by decide]
      exact ModularSum193404649_9486_13907.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13907 36293 9486 86584982
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 14657 + 6262 * 3 = 34673 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14657, modularPower (14657 ^ 2) i 13700) % 14657 ^ 2 = 22395896 := by
      rw [show (14657 : ℕ) ^ 2 = 214827649 by decide]
      exact ModularSum214827649_13700_14657.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14657 34673 13700 22395896
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 15199 + 6262 * 3 = 33191 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15199, modularPower (15199 ^ 2) i 12184) % 15199 ^ 2 = 81481839 := by
      rw [show (15199 : ℕ) ^ 2 = 231009601 by decide]
      exact ModularSum231009601_12184_15199.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15199 33191 12184 81481839
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16229 + 6262 * 3 = 31223 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16229, modularPower (16229 ^ 2) i 2246) % 16229 ^ 2 = 4820013 := by
      rw [show (16229 : ℕ) ^ 2 = 263380441 by decide]
      exact ModularSum263380441_2246_16229.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16229 31223 2246 4820013
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 16493 + 6262 * 3 = 30817 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16493, modularPower (16493 ^ 2) i 992) % 16493 ^ 2 = 255064245 := by
      rw [show (16493 : ℕ) ^ 2 = 272019049 by decide]
      exact ModularSum272019049_992_16493.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16493 30817 992 255064245
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 17137 + 6262 * 2 = 29527 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17137, modularPower (17137 ^ 2) i 13022) % 17137 ^ 2 = 246035909 := by
      rw [show (17137 : ℕ) ^ 2 = 293676769 by decide]
      exact ModularSum293676769_13022_17137.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17137 29527 13022 246035909
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 17393 + 6262 * 2 = 29033 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17393, modularPower (17393 ^ 2) i 316) % 17393 ^ 2 = 182035138 := by
      rw [show (17393 : ℕ) ^ 2 = 302516449 by decide]
      exact ModularSum302516449_316_17393.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17393 29033 316 182035138
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 17923 + 6262 * 2 = 28099 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17923, modularPower (17923 ^ 2) i 7916) % 17923 ^ 2 = 151592734 := by
      rw [show (17923 : ℕ) ^ 2 = 321233929 by decide]
      exact ModularSum321233929_7916_17923.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17923 28099 7916 151592734
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18097 + 6262 * 2 = 27997 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18097, modularPower (18097 ^ 2) i 13064) % 18097 ^ 2 = 227244029 := by
      rw [show (18097 : ℕ) ^ 2 = 327501409 by decide]
      exact ModularSum327501409_13064_18097.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18097 27997 13064 227244029
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18253 + 6262 * 2 = 27791 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18253, modularPower (18253 ^ 2) i 3958) % 18253 ^ 2 = 27452512 := by
      rw [show (18253 : ℕ) ^ 2 = 333172009 by decide]
      exact ModularSum333172009_3958_18253.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18253 27791 3958 27452512
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18617 + 6262 * 2 = 27437 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18617, modularPower (18617 ^ 2) i 12248) % 18617 ^ 2 = 234294945 := by
      rw [show (18617 : ℕ) ^ 2 = 346592689 by decide]
      exact ModularSum346592689_12248_18617.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18617 27437 12248 234294945
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 18973 + 6262 * 2 = 26539 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18973, modularPower (18973 ^ 2) i 62) % 18973 ^ 2 = 109607021 := by
      rw [show (18973 : ℕ) ^ 2 = 359974729 by decide]
      exact ModularSum359974729_62_18973.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18973 26539 62 109607021
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 19231 + 6262 * 2 = 26153 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19231, modularPower (19231 ^ 2) i 14326) % 19231 ^ 2 = 172078988 := by
      rw [show (19231 : ℕ) ^ 2 = 369831361 by decide]
      exact ModularSum369831361_14326_19231.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19231 26153 14326 172078988
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 19609 + 6262 * 2 = 25577 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19609, modularPower (19609 ^ 2) i 10996) % 19609 ^ 2 = 78259519 := by
      rw [show (19609 : ℕ) ^ 2 = 384512881 by decide]
      exact ModularSum384512881_10996_19609.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19609 25577 10996 78259519
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20201 + 6262 * 2 = 25307 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20201, modularPower (20201 ^ 2) i 8538) % 20201 ^ 2 = 388525833 := by
      rw [show (20201 : ℕ) ^ 2 = 408080401 by decide]
      exact ModularSum408080401_8538_20201.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20201 25307 8538 388525833
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20389 + 6262 * 2 = 24593 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20389, modularPower (20389 ^ 2) i 15004) % 20389 ^ 2 = 408187780 := by
      rw [show (20389 : ℕ) ^ 2 = 415711321 by decide]
      exact ModularSum415711321_15004_20389.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20389 24593 15004 408187780
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 20719 + 6262 * 2 = 24107 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20719, modularPower (20719 ^ 2) i 10072) % 20719 ^ 2 = 281591929 := by
      rw [show (20719 : ℕ) ^ 2 = 429276961 by decide]
      exact ModularSum429276961_10072_20719.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20719 24107 10072 281591929
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 21517 + 6262 * 2 = 23623 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21517, modularPower (21517 ^ 2) i 6830) % 21517 ^ 2 = 104959926 := by
      rw [show (21517 : ℕ) ^ 2 = 462981289 by decide]
      exact ModularSum462981289_6830_21517.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21517 23623 6830 104959926
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 21613 + 6262 * 1 = 23173 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21613, modularPower (21613 ^ 2) i 7916) % 21613 ^ 2 = 169899793 := by
      rw [show (21613 : ℕ) ^ 2 = 467121769 by decide]
      exact ModularSum467121769_7916_21613.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21613 23173 7916 169899793
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 22051 + 6262 * 1 = 22993 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 22051, modularPower (22051 ^ 2) i 18656) % 22051 ^ 2 = 458263882 := by
      rw [show (22051 : ℕ) ^ 2 = 486246601 by decide]
      exact ModularSum486246601_18656_22051.residue
    exact not_quartic_zero_three_primes_of_middle_sum 22051 22993 18656 458263882
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 11003 22303 + 6262 * 1 = 22907 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 22303, modularPower (22303 ^ 2) i 20074) % 22303 ^ 2 = 339228630 := by
      rw [show (22303 : ℕ) ^ 2 = 497423809 by decide]
      exact ModularSum497423809_20074_22303.residue
    exact not_quartic_zero_three_primes_of_middle_sum 22303 22907 20074 339228630
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_511771501 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    511771501 ≤ q * r := by
  have hqlo : 11003 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    11003 672272297 7463 8 499472933 511771501 primePairCandidates672272297
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage672272297 quartic_zero_three_prime_product_ge_499472933 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_511771501 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 511771501)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 511771501 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 511771501 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_511771501 hz

end OMA.A284760

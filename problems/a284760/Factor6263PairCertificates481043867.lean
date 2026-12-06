import Factor6263PairCertificates461049301
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [461049301, 481043867) with
-- screen_6263_prime_pairs.py 10831 481043867 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum118613881_8770_10891
import ModularSum124523281_4244_11159
import ModularSum131583841_3348_11471
import ModularSum137616361_4616_11731
import ModularSum139263601_11768_11801
import ModularSum145178401_1606_12049
import ModularSum150136009_10912_12253
import ModularSum151019521_7466_12289
import ModularSum166590649_4540_12907
import ModularSum168454441_1720_12979
import ModularSum176013289_6134_13267
import ModularSum197430601_10490_14051
import ModularSum201838849_13090_14207
import ModularSum204289849_8168_14293
import ModularSum209931121_9440_14489
import ModularSum214300321_1314_14639
import ModularSum215179561_11328_14669
import ModularSum219839929_6770_14827
import ModularSum228644641_14230_15121
import ModularSum232959169_12756_15263
import ModularSum259564321_15424_16111
import ModularSum283686649_6368_16843
import ModularSum296149681_15448_17209
import ModularSum308669761_1858_17569
import ModularSum312193561_11366_17669
import ModularSum320803921_6646_17911
import ModularSum332296441_10354_18229
import ModularSum362407369_13794_19037
import ModularSum379821121_14026_19489
import ModularSum387341761_10016_19681
import ModularSum391762849_11794_19793
import ModularSum394459321_8980_19861
import ModularSum396766561_1368_19919
import ModularSum399160441_10438_19979
import ModularSum399640081_13450_19991
import ModularSum430687009_19926_20753
import ModularSum457061641_8408_21379
import ModularSum458002801_12746_21401
import ModularSum464790481_15938_21559

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 461049301 481043867 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 461049301 481043867 primePairCandidates592076615 =
      [(10891, 5), (11159, 5), (11471, 4), (11731, 4), (11801, 4), (12049, 4), (12253, 4), (12289,
       4), (12907, 4), (12979, 4), (13267, 3), (14051, 3), (14207, 3), (14293, 3), (14489, 3),
       (14639, 3), (14669, 3), (14827, 3), (15121, 3), (15263, 3), (16111, 2), (16843, 2), (17209,
       2), (17569, 2), (17669, 2), (17911, 2), (18229, 2), (19037, 2), (19489, 2), (19681, 2),
       (19793, 2), (19861, 1), (19919, 2), (19979, 2), (19991, 2), (20753, 1), (21379, 1), (21401,
       1), (21559, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 10891 + 6262 * 5 = 43391 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10891, modularPower (10891 ^ 2) i 8770) % 10891 ^ 2 = 52069871 := by
      rw [show (10891 : ℕ) ^ 2 = 118613881 by decide]
      exact ModularSum118613881_8770_10891.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10891 43391 8770 52069871
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11159 + 6262 * 5 = 42281 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11159, modularPower (11159 ^ 2) i 4244) % 11159 ^ 2 = 93836031 := by
      rw [show (11159 : ℕ) ^ 2 = 124523281 by decide]
      exact ModularSum124523281_4244_11159.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11159 42281 4244 93836031
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11471 + 6262 * 4 = 41357 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11471, modularPower (11471 ^ 2) i 3348) % 11471 ^ 2 = 97480558 := by
      rw [show (11471 : ℕ) ^ 2 = 131583841 by decide]
      exact ModularSum131583841_3348_11471.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11471 41357 3348 97480558
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11731 + 6262 * 4 = 39313 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11731, modularPower (11731 ^ 2) i 4616) % 11731 ^ 2 = 22007356 := by
      rw [show (11731 : ℕ) ^ 2 = 137616361 by decide]
      exact ModularSum137616361_4616_11731.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11731 39313 4616 22007356
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11801 + 6262 * 4 = 39317 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11801, modularPower (11801 ^ 2) i 11768) % 11801 ^ 2 = 9204780 := by
      rw [show (11801 : ℕ) ^ 2 = 139263601 by decide]
      exact ModularSum139263601_11768_11801.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11801 39317 11768 9204780
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12049 + 6262 * 4 = 39503 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12049, modularPower (12049 ^ 2) i 1606) % 12049 ^ 2 = 110826702 := by
      rw [show (12049 : ℕ) ^ 2 = 145178401 by decide]
      exact ModularSum145178401_1606_12049.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12049 39503 1606 110826702
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12253 + 6262 * 4 = 38669 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12253, modularPower (12253 ^ 2) i 10912) % 12253 ^ 2 = 143556148 := by
      rw [show (12253 : ℕ) ^ 2 = 150136009 by decide]
      exact ModularSum150136009_10912_12253.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12253 38669 10912 143556148
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12289 + 6262 * 4 = 38011 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12289, modularPower (12289 ^ 2) i 7466) % 12289 ^ 2 = 149114726 := by
      rw [show (12289 : ℕ) ^ 2 = 151019521 by decide]
      exact ModularSum151019521_7466_12289.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12289 38011 7466 149114726
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12907 + 6262 * 4 = 36011 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12907, modularPower (12907 ^ 2) i 4540) % 12907 ^ 2 = 108896359 := by
      rw [show (12907 : ℕ) ^ 2 = 166590649 by decide]
      exact ModularSum166590649_4540_12907.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12907 36011 4540 108896359
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12979 + 6262 * 4 = 35969 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12979, modularPower (12979 ^ 2) i 1720) % 12979 ^ 2 = 127272074 := by
      rw [show (12979 : ℕ) ^ 2 = 168454441 by decide]
      exact ModularSum168454441_1720_12979.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12979 35969 1720 127272074
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13267 + 6262 * 3 = 35461 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13267, modularPower (13267 ^ 2) i 6134) % 13267 ^ 2 = 6288558 := by
      rw [show (13267 : ℕ) ^ 2 = 176013289 by decide]
      exact ModularSum176013289_6134_13267.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13267 35461 6134 6288558
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14051 + 6262 * 3 = 33461 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14051, modularPower (14051 ^ 2) i 10490) % 14051 ^ 2 = 91373653 := by
      rw [show (14051 : ℕ) ^ 2 = 197430601 by decide]
      exact ModularSum197430601_10490_14051.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14051 33461 10490 91373653
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14207 + 6262 * 3 = 33563 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14207, modularPower (14207 ^ 2) i 13090) % 14207 ^ 2 = 62453972 := by
      rw [show (14207 : ℕ) ^ 2 = 201838849 by decide]
      exact ModularSum201838849_13090_14207.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14207 33563 13090 62453972
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14293 + 6262 * 3 = 32257 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14293, modularPower (14293 ^ 2) i 8168) % 14293 ^ 2 = 157909064 := by
      rw [show (14293 : ℕ) ^ 2 = 204289849 by decide]
      exact ModularSum204289849_8168_14293.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14293 32257 8168 157909064
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14489 + 6262 * 3 = 32341 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14489, modularPower (14489 ^ 2) i 9440) % 14489 ^ 2 = 105494409 := by
      rw [show (14489 : ℕ) ^ 2 = 209931121 by decide]
      exact ModularSum209931121_9440_14489.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14489 32341 9440 105494409
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14639 + 6262 * 3 = 31957 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14639, modularPower (14639 ^ 2) i 1314) % 14639 ^ 2 = 210786961 := by
      rw [show (14639 : ℕ) ^ 2 = 214300321 by decide]
      exact ModularSum214300321_1314_14639.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14639 31957 1314 210786961
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14669 + 6262 * 3 = 31729 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14669, modularPower (14669 ^ 2) i 11328) % 14669 ^ 2 = 163676702 := by
      rw [show (14669 : ℕ) ^ 2 = 215179561 by decide]
      exact ModularSum215179561_11328_14669.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14669 31729 11328 163676702
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14827 + 6262 * 3 = 31393 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14827, modularPower (14827 ^ 2) i 6770) % 14827 ^ 2 = 90711586 := by
      rw [show (14827 : ℕ) ^ 2 = 219839929 by decide]
      exact ModularSum219839929_6770_14827.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14827 31393 6770 90711586
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15121 + 6262 * 3 = 30911 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15121, modularPower (15121 ^ 2) i 14230) % 15121 ^ 2 = 7031265 := by
      rw [show (15121 : ℕ) ^ 2 = 228644641 by decide]
      exact ModularSum228644641_14230_15121.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15121 30911 14230 7031265
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15263 + 6262 * 3 = 30431 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15263, modularPower (15263 ^ 2) i 12756) % 15263 ^ 2 = 215864609 := by
      rw [show (15263 : ℕ) ^ 2 = 232959169 by decide]
      exact ModularSum232959169_12756_15263.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15263 30431 12756 215864609
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16111 + 6262 * 2 = 29429 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16111, modularPower (16111 ^ 2) i 15424) % 16111 ^ 2 = 2513316 := by
      rw [show (16111 : ℕ) ^ 2 = 259564321 by decide]
      exact ModularSum259564321_15424_16111.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16111 29429 15424 2513316
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16843 + 6262 * 2 = 27457 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16843, modularPower (16843 ^ 2) i 6368) % 16843 ^ 2 = 85949829 := by
      rw [show (16843 : ℕ) ^ 2 = 283686649 by decide]
      exact ModularSum283686649_6368_16843.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16843 27457 6368 85949829
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17209 + 6262 * 2 = 27893 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17209, modularPower (17209 ^ 2) i 15448) % 17209 ^ 2 = 132664181 := by
      rw [show (17209 : ℕ) ^ 2 = 296149681 by decide]
      exact ModularSum296149681_15448_17209.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17209 27893 15448 132664181
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17569 + 6262 * 2 = 27299 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17569, modularPower (17569 ^ 2) i 1858) % 17569 ^ 2 = 276817164 := by
      rw [show (17569 : ℕ) ^ 2 = 308669761 by decide]
      exact ModularSum308669761_1858_17569.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17569 27299 1858 276817164
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17669 + 6262 * 2 = 26099 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17669, modularPower (17669 ^ 2) i 11366) % 17669 ^ 2 = 293270062 := by
      rw [show (17669 : ℕ) ^ 2 = 312193561 by decide]
      exact ModularSum312193561_11366_17669.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17669 26099 11366 293270062
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17911 + 6262 * 2 = 26633 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17911, modularPower (17911 ^ 2) i 6646) % 17911 ^ 2 = 278730982 := by
      rw [show (17911 : ℕ) ^ 2 = 320803921 by decide]
      exact ModularSum320803921_6646_17911.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17911 26633 6646 278730982
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18229 + 6262 * 2 = 25919 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18229, modularPower (18229 ^ 2) i 10354) % 18229 ^ 2 = 211128278 := by
      rw [show (18229 : ℕ) ^ 2 = 332296441 by decide]
      exact ModularSum332296441_10354_18229.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18229 25919 10354 211128278
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19037 + 6262 * 2 = 25111 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19037, modularPower (19037 ^ 2) i 13794) % 19037 ^ 2 = 275427316 := by
      rw [show (19037 : ℕ) ^ 2 = 362407369 by decide]
      exact ModularSum362407369_13794_19037.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19037 25111 13794 275427316
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19489 + 6262 * 2 = 24251 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19489, modularPower (19489 ^ 2) i 14026) % 19489 ^ 2 = 82672338 := by
      rw [show (19489 : ℕ) ^ 2 = 379821121 by decide]
      exact ModularSum379821121_14026_19489.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19489 24251 14026 82672338
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19681 + 6262 * 2 = 24373 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19681, modularPower (19681 ^ 2) i 10016) % 19681 ^ 2 = 138652645 := by
      rw [show (19681 : ℕ) ^ 2 = 387341761 by decide]
      exact ModularSum387341761_10016_19681.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19681 24373 10016 138652645
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19793 + 6262 * 2 = 24019 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19793, modularPower (19793 ^ 2) i 11794) % 19793 ^ 2 = 123349976 := by
      rw [show (19793 : ℕ) ^ 2 = 391762849 by decide]
      exact ModularSum391762849_11794_19793.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19793 24019 11794 123349976
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19861 + 6262 * 1 = 23321 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19861, modularPower (19861 ^ 2) i 8980) % 19861 ^ 2 = 171062793 := by
      rw [show (19861 : ℕ) ^ 2 = 394459321 by decide]
      exact ModularSum394459321_8980_19861.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19861 23321 8980 171062793
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19919 + 6262 * 2 = 23531 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19919, modularPower (19919 ^ 2) i 1368) % 19919 ^ 2 = 265918650 := by
      rw [show (19919 : ℕ) ^ 2 = 396766561 by decide]
      exact ModularSum396766561_1368_19919.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19919 23531 1368 265918650
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19979 + 6262 * 2 = 23833 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19979, modularPower (19979 ^ 2) i 10438) % 19979 ^ 2 = 29768710 := by
      rw [show (19979 : ℕ) ^ 2 = 399160441 by decide]
      exact ModularSum399160441_10438_19979.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19979 23833 10438 29768710
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19991 + 6262 * 2 = 24001 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19991, modularPower (19991 ^ 2) i 13450) % 19991 ^ 2 = 318836459 := by
      rw [show (19991 : ℕ) ^ 2 = 399640081 by decide]
      exact ModularSum399640081_13450_19991.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19991 24001 13450 318836459
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20753 + 6262 * 1 = 22783 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20753, modularPower (20753 ^ 2) i 19926) % 20753 ^ 2 = 11123608 := by
      rw [show (20753 : ℕ) ^ 2 = 430687009 by decide]
      exact ModularSum430687009_19926_20753.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20753 22783 19926 11123608
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 21379 + 6262 * 1 = 21649 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21379, modularPower (21379 ^ 2) i 8408) % 21379 ^ 2 = 183068377 := by
      rw [show (21379 : ℕ) ^ 2 = 457061641 by decide]
      exact ModularSum457061641_8408_21379.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21379 21649 8408 183068377
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 21401 + 6262 * 1 = 22123 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21401, modularPower (21401 ^ 2) i 12746) % 21401 ^ 2 = 222377791 := by
      rw [show (21401 : ℕ) ^ 2 = 458002801 by decide]
      exact ModularSum458002801_12746_21401.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21401 22123 12746 222377791
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 21559 + 6262 * 1 = 22039 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 21559, modularPower (21559 ^ 2) i 15938) % 21559 ^ 2 = 146622759 := by
      rw [show (21559 : ℕ) ^ 2 = 464790481 by decide]
      exact ModularSum464790481_15938_21559.residue
    exact not_quartic_zero_three_primes_of_middle_sum 21559 22039 15938 146622759
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_481043867 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    481043867 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 461049301 481043867 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_461049301 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_481043867 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 481043867)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 481043867 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 481043867 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_481043867 hz

end OMA.A284760

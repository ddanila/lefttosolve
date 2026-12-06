import Factor6263PairCertificates268304941
import Factor6263PairScreen423970931
import PrimeBatch10200
-- Generate modular sums for products in [268304941, 307404869) with
-- screen_6263_prime_pairs.py 10211 307404869 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum105001009_1566_10247
import ModularSum107267449_7348_10357
import ModularSum107972881_2118_10391
import ModularSum110901961_7136_10531
import ModularSum113188321_4208_10639
import ModularSum113784889_974_10667
import ModularSum117917881_3182_10859
import ModularSum119617969_1952_10937
import ModularSum122301481_790_11059
import ModularSum124567921_2666_11161
import ModularSum124835929_5918_11173
import ModularSum126585001_748_11251
import ModularSum127080529_4746_11273
import ModularSum127667401_572_11299
import ModularSum127938721_4474_11311
import ModularSum130804969_7570_11437
import ModularSum130942249_10396_11443
import ModularSum131033809_496_11447
import ModularSum134397649_5012_11593
import ModularSum135326689_10974_11633
import ModularSum136352329_1022_11677
import ModularSum136445761_2910_11681
import ModularSum137288089_3084_11717
import ModularSum137898049_9332_11743
import ModularSum144168049_7208_12007
import ModularSum148766809_6190_12197
import ModularSum149108521_6788_12211
import ModularSum149842081_76_12241
import ModularSum152448409_6834_12347
import ModularSum153983281_6350_12409
import ModularSum156025081_5570_12491
import ModularSum161366209_4424_12703
import ModularSum163353961_11024_12781
import ModularSum164070481_2608_12809
import ModularSum168298729_2234_12973
import ModularSum172843609_7930_13147
import ModularSum172948801_12484_13151
import ModularSum176013289_10180_13267
import ModularSum185858689_6644_13633
import ModularSum189915961_2620_13781
import ModularSum192571129_12614_13877
import ModularSum192626641_1562_13879
import ModularSum195972001_3604_13999
import ModularSum200194201_7088_14149
import ModularSum205664281_214_14341
import ModularSum210337009_3650_14503
import ModularSum211498849_3756_14543
import ModularSum214300321_8544_14639
import ModularSum217002361_1058_14731
import ModularSum218537089_6272_14783
import ModularSum219839929_13324_14827
import ModularSum224070961_8034_14969
import ModularSum233753521_7048_15289
import ModularSum234059401_13408_15299
import ModularSum237992329_5510_15427
import ModularSum239413729_9108_15473
import ModularSum244703449_9916_15643
import ModularSum249924481_14638_15809
import ModularSum252841801_13226_15901
import ModularSum255136729_9112_15973
import ModularSum266309761_10826_16319
import ModularSum271491529_12422_16477
import ModularSum271623361_760_16481
import ModularSum273803209_14816_16547
import ModularSum289374121_2998_17011
import ModularSum290804809_12278_17053
import ModularSum299047849_14386_17293

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10211 268304941 307404869 primePairCandidates423970931) :
    let r := partnerAtLeast 10211 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10211 268304941 307404869 primePairCandidates423970931 =
      [(10247, 3), (10357, 2), (10391, 2), (10531, 2), (10639, 2), (10667, 2), (10859, 2), (10937,
       2), (11059, 2), (11161, 2), (11173, 2), (11251, 2), (11273, 2), (11299, 2), (11311, 2),
       (11437, 2), (11443, 2), (11447, 2), (11593, 2), (11633, 2), (11677, 2), (11681, 2), (11717,
       2), (11743, 2), (12007, 2), (12197, 2), (12211, 2), (12241, 2), (12347, 1), (12409, 2),
       (12491, 2), (12703, 1), (12781, 2), (12809, 2), (12973, 1), (13147, 1), (13151, 1), (13267,
       2), (13633, 1), (13781, 1), (13877, 1), (13879, 1), (13999, 1), (14149, 1), (14341, 1),
       (14503, 1), (14543, 1), (14639, 1), (14731, 1), (14783, 1), (14827, 1), (14969, 1), (15289,
       1), (15299, 1), (15427, 1), (15473, 1), (15643, 1), (15809, 1), (15901, 1), (15973, 1),
       (16319, 1), (16477, 1), (16481, 1), (16547, 1), (17011, 1), (17053, 1), (17293, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10211 10247 + 6262 * 3 = 29917 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10247, modularPower (10247 ^ 2) i 1566) % 10247 ^ 2 = 1649767 := by
      rw [show (10247 : ℕ) ^ 2 = 105001009 by decide]
      exact ModularSum105001009_1566_10247.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10247 29917 1566 1649767
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10357 + 6262 * 2 = 27653 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10357, modularPower (10357 ^ 2) i 7348) % 10357 ^ 2 = 26969628 := by
      rw [show (10357 : ℕ) ^ 2 = 107267449 by decide]
      exact ModularSum107267449_7348_10357.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10357 27653 7348 26969628
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10391 + 6262 * 2 = 27947 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10391, modularPower (10391 ^ 2) i 2118) % 10391 ^ 2 = 166256 := by
      rw [show (10391 : ℕ) ^ 2 = 107972881 by decide]
      exact ModularSum107972881_2118_10391.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10391 27947 2118 166256
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10531 + 6262 * 2 = 28933 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10531, modularPower (10531 ^ 2) i 7136) % 10531 ^ 2 = 70652479 := by
      rw [show (10531 : ℕ) ^ 2 = 110901961 by decide]
      exact ModularSum110901961_7136_10531.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10531 28933 7136 70652479
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10639 + 6262 * 2 = 25219 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10639, modularPower (10639 ^ 2) i 4208) % 10639 ^ 2 = 16894732 := by
      rw [show (10639 : ℕ) ^ 2 = 113188321 by decide]
      exact ModularSum113188321_4208_10639.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10639 25219 4208 16894732
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10667 + 6262 * 2 = 26041 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10667, modularPower (10667 ^ 2) i 974) % 10667 ^ 2 = 38763878 := by
      rw [show (10667 : ℕ) ^ 2 = 113784889 by decide]
      exact ModularSum113784889_974_10667.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10667 26041 974 38763878
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10859 + 6262 * 2 = 27611 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10859, modularPower (10859 ^ 2) i 3182) % 10859 ^ 2 = 74633907 := by
      rw [show (10859 : ℕ) ^ 2 = 117917881 by decide]
      exact ModularSum117917881_3182_10859.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10859 27611 3182 74633907
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 10937 + 6262 * 2 = 26861 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10937, modularPower (10937 ^ 2) i 1952) % 10937 ^ 2 = 93817586 := by
      rw [show (10937 : ℕ) ^ 2 = 119617969 by decide]
      exact ModularSum119617969_1952_10937.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10937 26861 1952 93817586
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11059 + 6262 * 2 = 25439 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11059, modularPower (11059 ^ 2) i 790) % 11059 ^ 2 = 88472 := by
      rw [show (11059 : ℕ) ^ 2 = 122301481 by decide]
      exact ModularSum122301481_790_11059.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11059 25439 790 88472
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11161 + 6262 * 2 = 27283 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11161, modularPower (11161 ^ 2) i 2666) % 11161 ^ 2 = 18036176 := by
      rw [show (11161 : ℕ) ^ 2 = 124567921 by decide]
      exact ModularSum124567921_2666_11161.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11161 27283 2666 18036176
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11173 + 6262 * 2 = 26107 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11173, modularPower (11173 ^ 2) i 5918) % 11173 ^ 2 = 108422792 := by
      rw [show (11173 : ℕ) ^ 2 = 124835929 by decide]
      exact ModularSum124835929_5918_11173.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11173 26107 5918 108422792
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11251 + 6262 * 2 = 27077 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11251, modularPower (11251 ^ 2) i 748) % 11251 ^ 2 = 41414931 := by
      rw [show (11251 : ℕ) ^ 2 = 126585001 by decide]
      exact ModularSum126585001_748_11251.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11251 27077 748 41414931
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11273 + 6262 * 2 = 23819 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11273, modularPower (11273 ^ 2) i 4746) % 11273 ^ 2 = 35938324 := by
      rw [show (11273 : ℕ) ^ 2 = 127080529 by decide]
      exact ModularSum127080529_4746_11273.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11273 23819 4746 35938324
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11299 + 6262 * 2 = 24391 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11299, modularPower (11299 ^ 2) i 572) % 11299 ^ 2 = 8112682 := by
      rw [show (11299 : ℕ) ^ 2 = 127667401 by decide]
      exact ModularSum127667401_572_11299.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11299 24391 572 8112682
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11311 + 6262 * 2 = 25799 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11311, modularPower (11311 ^ 2) i 4474) % 11311 ^ 2 = 91720899 := by
      rw [show (11311 : ℕ) ^ 2 = 127938721 by decide]
      exact ModularSum127938721_4474_11311.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11311 25799 4474 91720899
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11437 + 6262 * 2 = 24659 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11437, modularPower (11437 ^ 2) i 7570) % 11437 ^ 2 = 24143507 := by
      rw [show (11437 : ℕ) ^ 2 = 130804969 by decide]
      exact ModularSum130804969_7570_11437.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11437 24659 7570 24143507
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11443 + 6262 * 2 = 26777 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11443, modularPower (11443 ^ 2) i 10396) % 11443 ^ 2 = 117874343 := by
      rw [show (11443 : ℕ) ^ 2 = 130942249 by decide]
      exact ModularSum130942249_10396_11443.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11443 26777 10396 117874343
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11447 + 6262 * 2 = 23603 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11447, modularPower (11447 ^ 2) i 496) % 11447 ^ 2 = 77541978 := by
      rw [show (11447 : ℕ) ^ 2 = 131033809 by decide]
      exact ModularSum131033809_496_11447.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11447 23603 496 77541978
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11593 + 6262 * 2 = 26161 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11593, modularPower (11593 ^ 2) i 5012) % 11593 ^ 2 = 48922460 := by
      rw [show (11593 : ℕ) ^ 2 = 134397649 by decide]
      exact ModularSum134397649_5012_11593.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11593 26161 5012 48922460
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11633 + 6262 * 2 = 24967 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11633, modularPower (11633 ^ 2) i 10974) % 11633 ^ 2 = 31676659 := by
      rw [show (11633 : ℕ) ^ 2 = 135326689 by decide]
      exact ModularSum135326689_10974_11633.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11633 24967 10974 31676659
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11677 + 6262 * 2 = 23011 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11677, modularPower (11677 ^ 2) i 1022) % 11677 ^ 2 = 46708000 := by
      rw [show (11677 : ℕ) ^ 2 = 136352329 by decide]
      exact ModularSum136352329_1022_11677.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11677 23011 1022 46708000
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11681 + 6262 * 2 = 24071 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11681, modularPower (11681 ^ 2) i 2910) % 11681 ^ 2 = 52424328 := by
      rw [show (11681 : ℕ) ^ 2 = 136445761 by decide]
      exact ModularSum136445761_2910_11681.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11681 24071 2910 52424328
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11717 + 6262 * 2 = 25913 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11717, modularPower (11717 ^ 2) i 3084) % 11717 ^ 2 = 124001011 := by
      rw [show (11717 : ℕ) ^ 2 = 137288089 by decide]
      exact ModularSum137288089_3084_11717.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11717 25913 3084 124001011
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 11743 + 6262 * 2 = 24691 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11743, modularPower (11743 ^ 2) i 9332) % 11743 ^ 2 = 89235057 := by
      rw [show (11743 : ℕ) ^ 2 = 137898049 by decide]
      exact ModularSum137898049_9332_11743.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11743 24691 9332 89235057
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12007 + 6262 * 2 = 24109 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12007, modularPower (12007 ^ 2) i 7208) % 12007 ^ 2 = 57993810 := by
      rw [show (12007 : ℕ) ^ 2 = 144168049 by decide]
      exact ModularSum144168049_7208_12007.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12007 24109 7208 57993810
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12197 + 6262 * 2 = 24023 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12197, modularPower (12197 ^ 2) i 6190) % 12197 ^ 2 = 127629408 := by
      rw [show (12197 : ℕ) ^ 2 = 148766809 by decide]
      exact ModularSum148766809_6190_12197.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12197 24023 6190 127629408
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12211 + 6262 * 2 = 23497 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12211, modularPower (12211 ^ 2) i 6788) % 12211 ^ 2 = 57782452 := by
      rw [show (12211 : ℕ) ^ 2 = 149108521 by decide]
      exact ModularSum149108521_6788_12211.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12211 23497 6788 57782452
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12241 + 6262 * 2 = 23753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12241, modularPower (12241 ^ 2) i 76) % 12241 ^ 2 = 39330333 := by
      rw [show (12241 : ℕ) ^ 2 = 149842081 by decide]
      exact ModularSum149842081_76_12241.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12241 23753 76 39330333
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12347 + 6262 * 1 = 22093 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12347, modularPower (12347 ^ 2) i 6834) % 12347 ^ 2 = 8025550 := by
      rw [show (12347 : ℕ) ^ 2 = 152448409 by decide]
      exact ModularSum152448409_6834_12347.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12347 22093 6834 8025550
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12409 + 6262 * 2 = 23767 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12409, modularPower (12409 ^ 2) i 6350) % 12409 ^ 2 = 3722700 := by
      rw [show (12409 : ℕ) ^ 2 = 153983281 by decide]
      exact ModularSum153983281_6350_12409.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12409 23767 6350 3722700
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12491 + 6262 * 2 = 22861 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12491, modularPower (12491 ^ 2) i 5570) % 12491 ^ 2 = 117215544 := by
      rw [show (12491 : ℕ) ^ 2 = 156025081 by decide]
      exact ModularSum156025081_5570_12491.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12491 22861 5570 117215544
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12703 + 6262 * 1 = 21673 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12703, modularPower (12703 ^ 2) i 4424) % 12703 ^ 2 = 45514849 := by
      rw [show (12703 : ℕ) ^ 2 = 161366209 by decide]
      exact ModularSum161366209_4424_12703.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12703 21673 4424 45514849
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12781 + 6262 * 2 = 23209 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12781, modularPower (12781 ^ 2) i 11024) % 12781 ^ 2 = 32706579 := by
      rw [show (12781 : ℕ) ^ 2 = 163353961 by decide]
      exact ModularSum163353961_11024_12781.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12781 23209 11024 32706579
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12809 + 6262 * 2 = 23917 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12809, modularPower (12809 ^ 2) i 2608) % 12809 ^ 2 = 35429694 := by
      rw [show (12809 : ℕ) ^ 2 = 164070481 by decide]
      exact ModularSum164070481_2608_12809.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12809 23917 2608 35429694
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 12973 + 6262 * 1 = 22531 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12973, modularPower (12973 ^ 2) i 2234) % 12973 ^ 2 = 150577611 := by
      rw [show (12973 : ℕ) ^ 2 = 168298729 by decide]
      exact ModularSum168298729_2234_12973.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12973 22531 2234 150577611
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13147 + 6262 * 1 = 22259 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13147, modularPower (13147 ^ 2) i 7930) % 13147 ^ 2 = 114733869 := by
      rw [show (13147 : ℕ) ^ 2 = 172843609 by decide]
      exact ModularSum172843609_7930_13147.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13147 22259 7930 114733869
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13151 + 6262 * 1 = 20549 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13151, modularPower (13151 ^ 2) i 12484) % 13151 ^ 2 = 69069052 := by
      rw [show (13151 : ℕ) ^ 2 = 172948801 by decide]
      exact ModularSum172948801_12484_13151.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13151 20549 12484 69069052
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13267 + 6262 * 2 = 22937 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13267, modularPower (13267 ^ 2) i 10180) % 13267 ^ 2 = 9207298 := by
      rw [show (13267 : ℕ) ^ 2 = 176013289 by decide]
      exact ModularSum176013289_10180_13267.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13267 22937 10180 9207298
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13633 + 6262 * 1 = 20929 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13633, modularPower (13633 ^ 2) i 6644) % 13633 ^ 2 = 16904920 := by
      rw [show (13633 : ℕ) ^ 2 = 185858689 by decide]
      exact ModularSum185858689_6644_13633.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13633 20929 6644 16904920
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13781 + 6262 * 1 = 19501 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13781, modularPower (13781 ^ 2) i 2620) % 13781 ^ 2 = 129169313 := by
      rw [show (13781 : ℕ) ^ 2 = 189915961 by decide]
      exact ModularSum189915961_2620_13781.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13781 19501 2620 129169313
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13877 + 6262 * 1 = 19603 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13877, modularPower (13877 ^ 2) i 12614) % 13877 ^ 2 = 161389510 := by
      rw [show (13877 : ℕ) ^ 2 = 192571129 by decide]
      exact ModularSum192571129_12614_13877.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13877 19603 12614 161389510
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13879 + 6262 * 1 = 19819 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13879, modularPower (13879 ^ 2) i 1562) % 13879 ^ 2 = 81317061 := by
      rw [show (13879 : ℕ) ^ 2 = 192626641 by decide]
      exact ModularSum192626641_1562_13879.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13879 19819 1562 81317061
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 13999 + 6262 * 1 = 20393 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13999, modularPower (13999 ^ 2) i 3604) % 13999 ^ 2 = 160148560 := by
      rw [show (13999 : ℕ) ^ 2 = 195972001 by decide]
      exact ModularSum195972001_3604_13999.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13999 20393 3604 160148560
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14149 + 6262 * 1 = 20341 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14149, modularPower (14149 ^ 2) i 7088) % 14149 ^ 2 = 195793862 := by
      rw [show (14149 : ℕ) ^ 2 = 200194201 by decide]
      exact ModularSum200194201_7088_14149.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14149 20341 7088 195793862
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14341 + 6262 * 1 = 19739 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14341, modularPower (14341 ^ 2) i 214) % 14341 ^ 2 = 42248586 := by
      rw [show (14341 : ℕ) ^ 2 = 205664281 by decide]
      exact ModularSum205664281_214_14341.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14341 19739 214 42248586
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14503 + 6262 * 1 = 20509 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14503, modularPower (14503 ^ 2) i 3650) % 14503 ^ 2 = 195355410 := by
      rw [show (14503 : ℕ) ^ 2 = 210337009 by decide]
      exact ModularSum210337009_3650_14503.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14503 20509 3650 195355410
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14543 + 6262 * 1 = 20143 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14543, modularPower (14543 ^ 2) i 3756) % 14543 ^ 2 = 75361826 := by
      rw [show (14543 : ℕ) ^ 2 = 211498849 by decide]
      exact ModularSum211498849_3756_14543.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14543 20143 3756 75361826
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14639 + 6262 * 1 = 19433 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14639, modularPower (14639 ^ 2) i 8544) % 14639 ^ 2 = 55496449 := by
      rw [show (14639 : ℕ) ^ 2 = 214300321 by decide]
      exact ModularSum214300321_8544_14639.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14639 19433 8544 55496449
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14731 + 6262 * 1 = 19267 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14731, modularPower (14731 ^ 2) i 1058) % 14731 ^ 2 = 140136003 := by
      rw [show (14731 : ℕ) ^ 2 = 217002361 by decide]
      exact ModularSum217002361_1058_14731.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14731 19267 1058 140136003
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14783 + 6262 * 1 = 18793 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14783, modularPower (14783 ^ 2) i 6272) % 14783 ^ 2 = 133253962 := by
      rw [show (14783 : ℕ) ^ 2 = 218537089 by decide]
      exact ModularSum218537089_6272_14783.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14783 18793 6272 133253962
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14827 + 6262 * 1 = 18869 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14827, modularPower (14827 ^ 2) i 13324) % 14827 ^ 2 = 138454526 := by
      rw [show (14827 : ℕ) ^ 2 = 219839929 by decide]
      exact ModularSum219839929_13324_14827.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14827 18869 13324 138454526
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 14969 + 6262 * 1 = 18731 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14969, modularPower (14969 ^ 2) i 8034) % 14969 ^ 2 = 111474143 := by
      rw [show (14969 : ℕ) ^ 2 = 224070961 by decide]
      exact ModularSum224070961_8034_14969.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14969 18731 8034 111474143
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15289 + 6262 * 1 = 19949 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15289, modularPower (15289 ^ 2) i 7048) % 15289 ^ 2 = 127479682 := by
      rw [show (15289 : ℕ) ^ 2 = 233753521 by decide]
      exact ModularSum233753521_7048_15289.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15289 19949 7048 127479682
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15299 + 6262 * 1 = 19753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15299, modularPower (15299 ^ 2) i 13408) % 15299 ^ 2 = 11336559 := by
      rw [show (15299 : ℕ) ^ 2 = 234059401 by decide]
      exact ModularSum234059401_13408_15299.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15299 19753 13408 11336559
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15427 + 6262 * 1 = 19417 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15427, modularPower (15427 ^ 2) i 5510) % 15427 ^ 2 = 146386803 := by
      rw [show (15427 : ℕ) ^ 2 = 237992329 by decide]
      exact ModularSum237992329_5510_15427.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15427 19417 5510 146386803
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15473 + 6262 * 1 = 18097 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15473, modularPower (15473 ^ 2) i 9108) % 15473 ^ 2 = 33622829 := by
      rw [show (15473 : ℕ) ^ 2 = 239413729 by decide]
      exact ModularSum239413729_9108_15473.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15473 18097 9108 33622829
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15643 + 6262 * 1 = 18251 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15643, modularPower (15643 ^ 2) i 9916) % 15643 ^ 2 = 23824289 := by
      rw [show (15643 : ℕ) ^ 2 = 244703449 by decide]
      exact ModularSum244703449_9916_15643.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15643 18251 9916 23824289
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15809 + 6262 * 1 = 19031 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15809, modularPower (15809 ^ 2) i 14638) % 15809 ^ 2 = 246240984 := by
      rw [show (15809 : ℕ) ^ 2 = 249924481 by decide]
      exact ModularSum249924481_14638_15809.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15809 19031 14638 246240984
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15901 + 6262 * 1 = 18583 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15901, modularPower (15901 ^ 2) i 13226) % 15901 ^ 2 = 39259569 := by
      rw [show (15901 : ℕ) ^ 2 = 252841801 by decide]
      exact ModularSum252841801_13226_15901.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15901 18583 13226 39259569
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 15973 + 6262 * 1 = 17093 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15973, modularPower (15973 ^ 2) i 9112) % 15973 ^ 2 = 32377271 := by
      rw [show (15973 : ℕ) ^ 2 = 255136729 by decide]
      exact ModularSum255136729_9112_15973.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15973 17093 9112 32377271
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 16319 + 6262 * 1 = 17117 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16319, modularPower (16319 ^ 2) i 10826) % 16319 ^ 2 = 19321696 := by
      rw [show (16319 : ℕ) ^ 2 = 266309761 by decide]
      exact ModularSum266309761_10826_16319.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16319 17117 10826 19321696
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 16477 + 6262 * 1 = 18451 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16477, modularPower (16477 ^ 2) i 12422) % 16477 ^ 2 = 127367210 := by
      rw [show (16477 : ℕ) ^ 2 = 271491529 by decide]
      exact ModularSum271491529_12422_16477.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16477 18451 12422 127367210
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 16481 + 6262 * 1 = 18301 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16481, modularPower (16481 ^ 2) i 760) % 16481 ^ 2 = 56925374 := by
      rw [show (16481 : ℕ) ^ 2 = 271623361 by decide]
      exact ModularSum271623361_760_16481.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16481 18301 760 56925374
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 16547 + 6262 * 1 = 17333 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16547, modularPower (16547 ^ 2) i 14816) % 16547 ^ 2 = 77208302 := by
      rw [show (16547 : ℕ) ^ 2 = 273803209 by decide]
      exact ModularSum273803209_14816_16547.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16547 17333 14816 77208302
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 17011 + 6262 * 1 = 17627 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17011, modularPower (17011 ^ 2) i 2998) % 17011 ^ 2 = 172457518 := by
      rw [show (17011 : ℕ) ^ 2 = 289374121 by decide]
      exact ModularSum289374121_2998_17011.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17011 17627 2998 172457518
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 17053 + 6262 * 1 = 17299 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17053, modularPower (17053 ^ 2) i 12278) % 17053 ^ 2 = 179073553 := by
      rw [show (17053 : ℕ) ^ 2 = 290804809 by decide]
      exact ModularSum290804809_12278_17053.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17053 17299 12278 179073553
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10211 17293 + 6262 * 1 = 17471 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17293, modularPower (17293 ^ 2) i 14386) % 17293 ^ 2 = 36211542 := by
      rw [show (17293 : ℕ) ^ 2 = 299047849 by decide]
      exact ModularSum299047849_14386_17293.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17293 17471 14386 36211542
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_307404869 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    307404869 ≤ q * r := by
  have hqlo : 10211 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10211 423970931 5190 5 268304941 307404869 primePairCandidates423970931
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage423970931 quartic_zero_three_prime_product_ge_268304941 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_307404869 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 307404869)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 307404869 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 307404869 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_307404869 hz

end OMA.A284760

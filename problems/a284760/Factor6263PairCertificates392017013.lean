import Factor6263PairCertificates335057861
import Factor6263PairScreen500485573
import PrimeBatch10400
-- Generate modular sums for products in [335057861, 392017013) with
-- screen_6263_prime_pairs.py 10427 392017013 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum111492481_1072_10559
import ModularSum113784889_998_10667
import ModularSum115197289_8716_10733
import ModularSum116402521_9176_10789
import ModularSum117310561_1784_10831
import ModularSum118091689_3232_10867
import ModularSum119006281_7730_10909
import ModularSum122832889_4340_11083
import ModularSum122921569_5072_11087
import ModularSum124791241_4166_11171
import ModularSum124835929_11104_11173
import ModularSum128074489_1258_11317
import ModularSum129254161_7812_11369
import ModularSum129937201_4156_11399
import ModularSum132181009_3848_11497
import ModularSum132871729_10310_11527
import ModularSum134397649_8182_11593
import ModularSum136913401_500_11701
import ModularSum138744841_8474_11779
import ModularSum139877929_5938_11827
import ModularSum142587481_7100_11941
import ModularSum143017681_6598_11959
import ModularSum144264121_9150_12011
import ModularSum144889369_8798_12037
import ModularSum145709041_1750_12071
import ModularSum145757329_1930_12073
import ModularSum146870161_5088_12119
import ModularSum147452449_4452_12143
import ModularSum149108521_7174_12211
import ModularSum150528361_4924_12269
import ModularSum150822961_1656_12281
import ModularSum153239641_6626_12379
import ModularSum153983281_3568_12409
import ModularSum154678969_6756_12437
import ModularSum156025081_5876_12491
import ModularSum156325009_10374_12503
import ModularSum156925729_6260_12527
import ModularSum157226521_10156_12539
import ModularSum158785201_3944_12601
import ModularSum159239161_9160_12619
import ModularSum159946609_9212_12647
import ModularSum162384049_590_12743
import ModularSum162894169_8038_12763
import ModularSum166126321_9752_12889
import ModularSum166848889_6566_12917
import ModularSum166900561_12226_12919
import ModularSum167780209_1606_12953
import ModularSum168143089_10258_12967
import ModularSum168298729_6784_12973
import ModularSum171583801_3658_13099
import ModularSum182601169_1990_13513
import ModularSum185858689_6286_13633
import ModularSum187607809_4398_13697
import ModularSum189915961_3646_13781
import ModularSum192460129_4312_13873
import ModularSum193293409_4262_13903
import ModularSum196812841_9596_14029
import ModularSum198274561_11078_14081
import ModularSum198330889_8822_14083
import ModularSum200477281_518_14159
import ModularSum203946961_9068_14281
import ModularSum205262929_11988_14327
import ModularSum208773601_1408_14449
import ModularSum209120521_5728_14461
import ModularSum216472369_14060_14713
import ModularSum231861529_14780_15227
import ModularSum232837081_6496_15259
import ModularSum232959169_1928_15263
import ModularSum233386729_8176_15277
import ModularSum239228089_9146_15467
import ModularSum239413729_6494_15473
import ModularSum242767561_7780_15581
import ModularSum247527289_12832_15733
import ModularSum247653169_13118_15737
import ModularSum251507881_9572_15859
import ModularSum253414561_14366_15919
import ModularSum253987969_14332_15937
import ModularSum255712081_15868_15991
import ModularSum258212761_2006_16069
import ModularSum259564321_8258_16111
import ModularSum260080129_7574_16127
import ModularSum262991089_3852_16217
import ModularSum266962921_15406_16339
import ModularSum267944161_11284_16369
import ModularSum276191161_14132_16619
import ModularSum278856601_5026_16699
import ModularSum284900641_6866_16879
import ModularSum289714441_16864_17021
import ModularSum290600209_1970_17047
import ModularSum292375801_10566_17099
import ModularSum298978681_1430_17291
import ModularSum301057201_16908_17351
import ModularSum304467601_8768_17449
import ModularSum306145009_9646_17497
import ModularSum310076881_13392_17609
import ModularSum313537849_11810_17707
import ModularSum323604121_11024_17989
import ModularSum325549849_1240_18043
import ModularSum326199721_4846_18061
import ModularSum328588129_3430_18127
import ModularSum330548761_4094_18181
import ModularSum335292721_5908_18311
import ModularSum345699649_1556_18593
import ModularSum357172201_16184_18899
import ModularSum369831361_5390_19231

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10427 335057861 392017013 primePairCandidates500485573) :
    let r := partnerAtLeast 10427 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10427 335057861 392017013 primePairCandidates500485573 =
      [(10559, 4), (10667, 3), (10733, 4), (10789, 3), (10831, 3), (10867, 3), (10909, 3), (11083,
       3), (11087, 3), (11171, 3), (11173, 3), (11317, 3), (11369, 3), (11399, 3), (11497, 3),
       (11527, 3), (11593, 3), (11701, 3), (11779, 2), (11827, 2), (11941, 3), (11959, 3), (12011,
       3), (12037, 2), (12071, 2), (12073, 2), (12119, 2), (12143, 2), (12211, 3), (12269, 3),
       (12281, 3), (12379, 2), (12409, 3), (12437, 2), (12491, 2), (12503, 3), (12527, 3), (12539,
       2), (12601, 2), (12619, 2), (12647, 2), (12743, 2), (12763, 2), (12889, 2), (12917, 3),
       (12919, 2), (12953, 2), (12967, 2), (12973, 2), (13099, 2), (13513, 2), (13633, 2), (13697,
       2), (13781, 2), (13873, 2), (13903, 2), (14029, 2), (14081, 2), (14083, 2), (14159, 2),
       (14281, 2), (14327, 2), (14449, 2), (14461, 2), (14713, 2), (15227, 2), (15259, 2), (15263,
       2), (15277, 1), (15467, 1), (15473, 2), (15581, 1), (15733, 1), (15737, 2), (15859, 1),
       (15919, 1), (15937, 1), (15991, 1), (16069, 1), (16111, 2), (16127, 1), (16217, 1), (16339,
       1), (16369, 2), (16619, 1), (16699, 1), (16879, 1), (17021, 1), (17047, 1), (17099, 1),
       (17291, 1), (17351, 1), (17449, 1), (17497, 1), (17609, 1), (17707, 1), (17989, 1), (18043,
       1), (18061, 1), (18127, 1), (18181, 1), (18311, 1), (18593, 1), (18899, 1), (19231, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10427 10559 + 6262 * 4 = 36541 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10559, modularPower (10559 ^ 2) i 1072) % 10559 ^ 2 = 108092483 := by
      rw [show (10559 : ℕ) ^ 2 = 111492481 by decide]
      exact ModularSum111492481_1072_10559.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10559 36541 1072 108092483
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10667 + 6262 * 3 = 32303 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10667, modularPower (10667 ^ 2) i 998) % 10667 ^ 2 = 25408794 := by
      rw [show (10667 : ℕ) ^ 2 = 113784889 by decide]
      exact ModularSum113784889_998_10667.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10667 32303 998 25408794
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10733 + 6262 * 4 = 35801 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10733, modularPower (10733 ^ 2) i 8716) % 10733 ^ 2 = 4593724 := by
      rw [show (10733 : ℕ) ^ 2 = 115197289 by decide]
      exact ModularSum115197289_8716_10733.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10733 35801 8716 4593724
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10789 + 6262 * 3 = 31189 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10789, modularPower (10789 ^ 2) i 9176) % 10789 ^ 2 = 78371296 := by
      rw [show (10789 : ℕ) ^ 2 = 116402521 by decide]
      exact ModularSum116402521_9176_10789.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10789 31189 9176 78371296
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10831 + 6262 * 3 = 34759 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10831, modularPower (10831 ^ 2) i 1784) % 10831 ^ 2 = 50656587 := by
      rw [show (10831 : ℕ) ^ 2 = 117310561 by decide]
      exact ModularSum117310561_1784_10831.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10831 34759 1784 50656587
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10867 + 6262 * 3 = 32831 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10867, modularPower (10867 ^ 2) i 3232) % 10867 ^ 2 = 20375625 := by
      rw [show (10867 : ℕ) ^ 2 = 118091689 by decide]
      exact ModularSum118091689_3232_10867.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10867 32831 3232 20375625
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 10909 + 6262 * 3 = 32983 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10909, modularPower (10909 ^ 2) i 7730) % 10909 ^ 2 = 95890110 := by
      rw [show (10909 : ℕ) ^ 2 = 119006281 by decide]
      exact ModularSum119006281_7730_10909.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10909 32983 7730 95890110
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11083 + 6262 * 3 = 33889 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11083, modularPower (11083 ^ 2) i 4340) % 11083 ^ 2 = 85793503 := by
      rw [show (11083 : ℕ) ^ 2 = 122832889 by decide]
      exact ModularSum122832889_4340_11083.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11083 33889 4340 85793503
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11087 + 6262 * 3 = 30763 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11087, modularPower (11087 ^ 2) i 5072) % 11087 ^ 2 = 4978063 := by
      rw [show (11087 : ℕ) ^ 2 = 122921569 by decide]
      exact ModularSum122921569_5072_11087.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11087 30763 5072 4978063
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11171 + 6262 * 3 = 30493 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11171, modularPower (11171 ^ 2) i 4166) % 11171 ^ 2 = 79258245 := by
      rw [show (11171 : ℕ) ^ 2 = 124791241 by decide]
      exact ModularSum124791241_4166_11171.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11171 30493 4166 79258245
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11173 + 6262 * 3 = 32369 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11173, modularPower (11173 ^ 2) i 11104) % 11173 ^ 2 = 69831250 := by
      rw [show (11173 : ℕ) ^ 2 = 124835929 by decide]
      exact ModularSum124835929_11104_11173.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11173 32369 11104 69831250
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11317 + 6262 * 3 = 31079 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11317, modularPower (11317 ^ 2) i 1258) % 11317 ^ 2 = 123355300 := by
      rw [show (11317 : ℕ) ^ 2 = 128074489 by decide]
      exact ModularSum128074489_1258_11317.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11317 31079 1258 123355300
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11369 + 6262 * 3 = 32321 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11369, modularPower (11369 ^ 2) i 7812) % 11369 ^ 2 = 67679657 := by
      rw [show (11369 : ℕ) ^ 2 = 129254161 by decide]
      exact ModularSum129254161_7812_11369.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11369 32321 7812 67679657
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11399 + 6262 * 3 = 31847 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11399, modularPower (11399 ^ 2) i 4156) % 11399 ^ 2 = 20449806 := by
      rw [show (11399 : ℕ) ^ 2 = 129937201 by decide]
      exact ModularSum129937201_4156_11399.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11399 31847 4156 20449806
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11497 + 6262 * 3 = 31069 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11497, modularPower (11497 ^ 2) i 3848) % 11497 ^ 2 = 89090253 := by
      rw [show (11497 : ℕ) ^ 2 = 132181009 by decide]
      exact ModularSum132181009_3848_11497.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11497 31069 3848 89090253
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11527 + 6262 * 3 = 30553 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11527, modularPower (11527 ^ 2) i 10310) % 11527 ^ 2 = 75536431 := by
      rw [show (11527 : ℕ) ^ 2 = 132871729 by decide]
      exact ModularSum132871729_10310_11527.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11527 30553 10310 75536431
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11593 + 6262 * 3 = 32423 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11593, modularPower (11593 ^ 2) i 8182) % 11593 ^ 2 = 115130083 := by
      rw [show (11593 : ℕ) ^ 2 = 134397649 by decide]
      exact ModularSum134397649_8182_11593.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11593 32423 8182 115130083
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11701 + 6262 * 3 = 30781 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11701, modularPower (11701 ^ 2) i 500) % 11701 ^ 2 = 100558394 := by
      rw [show (11701 : ℕ) ^ 2 = 136913401 by decide]
      exact ModularSum136913401_500_11701.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11701 30781 500 100558394
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11779 + 6262 * 2 = 29137 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11779, modularPower (11779 ^ 2) i 8474) % 11779 ^ 2 = 53712240 := by
      rw [show (11779 : ℕ) ^ 2 = 138744841 by decide]
      exact ModularSum138744841_8474_11779.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11779 29137 8474 53712240
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11827 + 6262 * 2 = 28619 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11827, modularPower (11827 ^ 2) i 5938) % 11827 ^ 2 = 189232 := by
      rw [show (11827 : ℕ) ^ 2 = 139877929 by decide]
      exact ModularSum139877929_5938_11827.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11827 28619 5938 189232
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11941 + 6262 * 3 = 30241 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11941, modularPower (11941 ^ 2) i 7100) % 11941 ^ 2 = 49686501 := by
      rw [show (11941 : ℕ) ^ 2 = 142587481 by decide]
      exact ModularSum142587481_7100_11941.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11941 30241 7100 49686501
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 11959 + 6262 * 3 = 32213 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11959, modularPower (11959 ^ 2) i 6598) % 11959 ^ 2 = 122806971 := by
      rw [show (11959 : ℕ) ^ 2 = 143017681 by decide]
      exact ModularSum143017681_6598_11959.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11959 32213 6598 122806971
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12011 + 6262 * 3 = 29851 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12011, modularPower (12011 ^ 2) i 9150) % 12011 ^ 2 = 20742997 := by
      rw [show (12011 : ℕ) ^ 2 = 144264121 by decide]
      exact ModularSum144264121_9150_12011.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12011 29851 9150 20742997
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12037 + 6262 * 2 = 28603 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12037, modularPower (12037 ^ 2) i 8798) % 12037 ^ 2 = 86293253 := by
      rw [show (12037 : ℕ) ^ 2 = 144889369 by decide]
      exact ModularSum144889369_8798_12037.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12037 28603 8798 86293253
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12071 + 6262 * 2 = 28621 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12071, modularPower (12071 ^ 2) i 1750) % 12071 ^ 2 = 114469293 := by
      rw [show (12071 : ℕ) ^ 2 = 145709041 by decide]
      exact ModularSum145709041_1750_12071.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12071 28621 1750 114469293
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12073 + 6262 * 2 = 28859 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12073, modularPower (12073 ^ 2) i 1930) % 12073 ^ 2 = 90933836 := by
      rw [show (12073 : ℕ) ^ 2 = 145757329 by decide]
      exact ModularSum145757329_1930_12073.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12073 28859 1930 90933836
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12119 + 6262 * 2 = 28627 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12119, modularPower (12119 ^ 2) i 5088) % 12119 ^ 2 = 88420224 := by
      rw [show (12119 : ℕ) ^ 2 = 146870161 by decide]
      exact ModularSum146870161_5088_12119.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12119 28627 5088 88420224
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12143 + 6262 * 2 = 27817 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12143, modularPower (12143 ^ 2) i 4452) % 12143 ^ 2 = 47479130 := by
      rw [show (12143 : ℕ) ^ 2 = 147452449 by decide]
      exact ModularSum147452449_4452_12143.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12143 27817 4452 47479130
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12211 + 6262 * 3 = 29759 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12211, modularPower (12211 ^ 2) i 7174) % 12211 ^ 2 = 83388919 := by
      rw [show (12211 : ℕ) ^ 2 = 149108521 by decide]
      exact ModularSum149108521_7174_12211.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12211 29759 7174 83388919
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12269 + 6262 * 3 = 31469 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12269, modularPower (12269 ^ 2) i 4924) % 12269 ^ 2 = 74399216 := by
      rw [show (12269 : ℕ) ^ 2 = 150528361 by decide]
      exact ModularSum150528361_4924_12269.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12269 31469 4924 74399216
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12281 + 6262 * 3 = 31013 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12281, modularPower (12281 ^ 2) i 1656) % 12281 ^ 2 = 91984690 := by
      rw [show (12281 : ℕ) ^ 2 = 150822961 by decide]
      exact ModularSum150822961_1656_12281.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12281 31013 1656 91984690
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12379 + 6262 * 2 = 27271 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12379, modularPower (12379 ^ 2) i 6626) % 12379 ^ 2 = 56237797 := by
      rw [show (12379 : ℕ) ^ 2 = 153239641 by decide]
      exact ModularSum153239641_6626_12379.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12379 27271 6626 56237797
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12409 + 6262 * 3 = 30029 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12409, modularPower (12409 ^ 2) i 3568) % 12409 ^ 2 = 92112007 := by
      rw [show (12409 : ℕ) ^ 2 = 153983281 by decide]
      exact ModularSum153983281_3568_12409.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12409 30029 3568 92112007
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12437 + 6262 * 2 = 28753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12437, modularPower (12437 ^ 2) i 6756) % 12437 ^ 2 = 25620220 := by
      rw [show (12437 : ℕ) ^ 2 = 154678969 by decide]
      exact ModularSum154678969_6756_12437.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12437 28753 6756 25620220
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12491 + 6262 * 2 = 29123 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12491, modularPower (12491 ^ 2) i 5876) % 12491 ^ 2 = 57858312 := by
      rw [show (12491 : ℕ) ^ 2 = 156025081 by decide]
      exact ModularSum156025081_5876_12491.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12491 29123 5876 57858312
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12503 + 6262 * 3 = 30557 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12503, modularPower (12503 ^ 2) i 10374) % 12503 ^ 2 = 31882650 := by
      rw [show (12503 : ℕ) ^ 2 = 156325009 by decide]
      exact ModularSum156325009_10374_12503.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12503 30557 10374 31882650
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12527 + 6262 * 3 = 30319 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12527, modularPower (12527 ^ 2) i 6260) % 12527 ^ 2 = 81676040 := by
      rw [show (12527 : ℕ) ^ 2 = 156925729 by decide]
      exact ModularSum156925729_6260_12527.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12527 30319 6260 81676040
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12539 + 6262 * 2 = 28607 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12539, modularPower (12539 ^ 2) i 10156) % 12539 ^ 2 = 86381171 := by
      rw [show (12539 : ℕ) ^ 2 = 157226521 by decide]
      exact ModularSum157226521_10156_12539.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12539 28607 10156 86381171
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12601 + 6262 * 2 = 28669 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12601, modularPower (12601 ^ 2) i 3944) % 12601 ^ 2 = 121788665 := by
      rw [show (12601 : ℕ) ^ 2 = 158785201 by decide]
      exact ModularSum158785201_3944_12601.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12601 28669 3944 121788665
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12619 + 6262 * 2 = 27917 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12619, modularPower (12619 ^ 2) i 9160) % 12619 ^ 2 = 80294697 := by
      rw [show (12619 : ℕ) ^ 2 = 159239161 by decide]
      exact ModularSum159239161_9160_12619.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12619 27917 9160 80294697
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12647 + 6262 * 2 = 27773 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12647, modularPower (12647 ^ 2) i 9212) % 12647 ^ 2 = 99999829 := by
      rw [show (12647 : ℕ) ^ 2 = 159946609 by decide]
      exact ModularSum159946609_9212_12647.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12647 27773 9212 99999829
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12743 + 6262 * 2 = 28723 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12743, modularPower (12743 ^ 2) i 590) % 12743 ^ 2 = 95253925 := by
      rw [show (12743 : ℕ) ^ 2 = 162384049 by decide]
      exact ModularSum162384049_590_12743.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12743 28723 590 95253925
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12763 + 6262 * 2 = 26267 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12763, modularPower (12763 ^ 2) i 8038) % 12763 ^ 2 = 82410691 := by
      rw [show (12763 : ℕ) ^ 2 = 162894169 by decide]
      exact ModularSum162894169_8038_12763.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12763 26267 8038 82410691
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12889 + 6262 * 2 = 27253 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12889, modularPower (12889 ^ 2) i 9752) % 12889 ^ 2 = 112211634 := by
      rw [show (12889 : ℕ) ^ 2 = 166126321 by decide]
      exact ModularSum166126321_9752_12889.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12889 27253 9752 112211634
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12917 + 6262 * 3 = 30203 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12917, modularPower (12917 ^ 2) i 6566) % 12917 ^ 2 = 160312887 := by
      rw [show (12917 : ℕ) ^ 2 = 166848889 by decide]
      exact ModularSum166848889_6566_12917.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12917 30203 6566 160312887
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12919 + 6262 * 2 = 26927 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12919, modularPower (12919 ^ 2) i 12226) % 12919 ^ 2 = 115818835 := by
      rw [show (12919 : ℕ) ^ 2 = 166900561 by decide]
      exact ModularSum166900561_12226_12919.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12919 26927 12226 115818835
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12953 + 6262 * 2 = 27143 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12953, modularPower (12953 ^ 2) i 1606) % 12953 ^ 2 = 100644810 := by
      rw [show (12953 : ℕ) ^ 2 = 167780209 by decide]
      exact ModularSum167780209_1606_12953.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12953 27143 1606 100644810
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12967 + 6262 * 2 = 26681 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12967, modularPower (12967 ^ 2) i 10258) % 12967 ^ 2 = 66416974 := by
      rw [show (12967 : ℕ) ^ 2 = 168143089 by decide]
      exact ModularSum168143089_10258_12967.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12967 26681 10258 66416974
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 12973 + 6262 * 2 = 28793 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12973, modularPower (12973 ^ 2) i 6784) % 12973 ^ 2 = 154832755 := by
      rw [show (12973 : ℕ) ^ 2 = 168298729 by decide]
      exact ModularSum168298729_6784_12973.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12973 28793 6784 154832755
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13099 + 6262 * 2 = 27809 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13099, modularPower (13099 ^ 2) i 3658) % 13099 ^ 2 = 58198857 := by
      rw [show (13099 : ℕ) ^ 2 = 171583801 by decide]
      exact ModularSum171583801_3658_13099.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13099 27809 3658 58198857
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13513 + 6262 * 2 = 27527 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13513, modularPower (13513 ^ 2) i 1990) % 13513 ^ 2 = 89604703 := by
      rw [show (13513 : ℕ) ^ 2 = 182601169 by decide]
      exact ModularSum182601169_1990_13513.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13513 27527 1990 89604703
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13633 + 6262 * 2 = 27191 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13633, modularPower (13633 ^ 2) i 6286) % 13633 ^ 2 = 106596427 := by
      rw [show (13633 : ℕ) ^ 2 = 185858689 by decide]
      exact ModularSum185858689_6286_13633.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13633 27191 6286 106596427
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13697 + 6262 * 2 = 26647 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13697, modularPower (13697 ^ 2) i 4398) % 13697 ^ 2 = 60705104 := by
      rw [show (13697 : ℕ) ^ 2 = 187607809 by decide]
      exact ModularSum187607809_4398_13697.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13697 26647 4398 60705104
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13781 + 6262 * 2 = 25763 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13781, modularPower (13781 ^ 2) i 3646) % 13781 ^ 2 = 49335980 := by
      rw [show (13781 : ℕ) ^ 2 = 189915961 by decide]
      exact ModularSum189915961_3646_13781.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13781 25763 3646 49335980
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13873 + 6262 * 2 = 26573 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13873, modularPower (13873 ^ 2) i 4312) % 13873 ^ 2 = 117643040 := by
      rw [show (13873 : ℕ) ^ 2 = 192460129 by decide]
      exact ModularSum192460129_4312_13873.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13873 26573 4312 117643040
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 13903 + 6262 * 2 = 28111 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13903, modularPower (13903 ^ 2) i 4262) % 13903 ^ 2 = 28542859 := by
      rw [show (13903 : ℕ) ^ 2 = 193293409 by decide]
      exact ModularSum193293409_4262_13903.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13903 28111 4262 28542859
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14029 + 6262 * 2 = 24709 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14029, modularPower (14029 ^ 2) i 9596) % 14029 ^ 2 = 117675252 := by
      rw [show (14029 : ℕ) ^ 2 = 196812841 by decide]
      exact ModularSum196812841_9596_14029.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14029 24709 9596 117675252
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14081 + 6262 * 2 = 26687 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14081, modularPower (14081 ^ 2) i 11078) % 14081 ^ 2 = 23388541 := by
      rw [show (14081 : ℕ) ^ 2 = 198274561 by decide]
      exact ModularSum198274561_11078_14081.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14081 26687 11078 23388541
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14083 + 6262 * 2 = 27673 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14083, modularPower (14083 ^ 2) i 8822) % 14083 ^ 2 = 118198619 := by
      rw [show (14083 : ℕ) ^ 2 = 198330889 by decide]
      exact ModularSum198330889_8822_14083.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14083 27673 8822 118198619
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14159 + 6262 * 2 = 25253 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14159, modularPower (14159 ^ 2) i 518) % 14159 ^ 2 = 188512926 := by
      rw [show (14159 : ℕ) ^ 2 = 200477281 by decide]
      exact ModularSum200477281_518_14159.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14159 25253 518 188512926
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14281 + 6262 * 2 = 25057 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14281, modularPower (14281 ^ 2) i 9068) % 14281 ^ 2 = 179026616 := by
      rw [show (14281 : ℕ) ^ 2 = 203946961 by decide]
      exact ModularSum203946961_9068_14281.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14281 25057 9068 179026616
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14327 + 6262 * 2 = 24317 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14327, modularPower (14327 ^ 2) i 11988) % 14327 ^ 2 = 155175737 := by
      rw [show (14327 : ℕ) ^ 2 = 205262929 by decide]
      exact ModularSum205262929_11988_14327.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14327 24317 11988 155175737
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14449 + 6262 * 2 = 23189 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14449, modularPower (14449 ^ 2) i 1408) % 14449 ^ 2 = 137294398 := by
      rw [show (14449 : ℕ) ^ 2 = 208773601 by decide]
      exact ModularSum208773601_1408_14449.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14449 23189 1408 137294398
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14461 + 6262 * 2 = 23957 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14461, modularPower (14461 ^ 2) i 5728) % 14461 ^ 2 = 56354517 := by
      rw [show (14461 : ℕ) ^ 2 = 209120521 by decide]
      exact ModularSum209120521_5728_14461.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14461 23957 5728 56354517
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 14713 + 6262 * 2 = 26497 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14713, modularPower (14713 ^ 2) i 14060) % 14713 ^ 2 = 205511184 := by
      rw [show (14713 : ℕ) ^ 2 = 216472369 by decide]
      exact ModularSum216472369_14060_14713.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14713 26497 14060 205511184
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15227 + 6262 * 2 = 25033 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15227, modularPower (15227 ^ 2) i 14780) % 15227 ^ 2 = 211609619 := by
      rw [show (15227 : ℕ) ^ 2 = 231861529 by decide]
      exact ModularSum231861529_14780_15227.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15227 25033 14780 211609619
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15259 + 6262 * 2 = 24083 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15259, modularPower (15259 ^ 2) i 6496) % 15259 ^ 2 = 23300493 := by
      rw [show (15259 : ℕ) ^ 2 = 232837081 by decide]
      exact ModularSum232837081_6496_15259.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15259 24083 6496 23300493
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15263 + 6262 * 2 = 24169 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15263, modularPower (15263 ^ 2) i 1928) % 15263 ^ 2 = 69065075 := by
      rw [show (15263 : ℕ) ^ 2 = 232959169 by decide]
      exact ModularSum232959169_1928_15263.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15263 24169 1928 69065075
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15277 + 6262 * 1 = 22397 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15277, modularPower (15277 ^ 2) i 8176) % 15277 ^ 2 = 119145323 := by
      rw [show (15277 : ℕ) ^ 2 = 233386729 by decide]
      exact ModularSum233386729_8176_15277.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15277 22397 8176 119145323
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15467 + 6262 * 1 = 21683 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15467, modularPower (15467 ^ 2) i 9146) % 15467 ^ 2 = 209918124 := by
      rw [show (15467 : ℕ) ^ 2 = 239228089 by decide]
      exact ModularSum239228089_9146_15467.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15467 21683 9146 209918124
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15473 + 6262 * 2 = 24359 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15473, modularPower (15473 ^ 2) i 6494) % 15473 ^ 2 = 167680901 := by
      rw [show (15473 : ℕ) ^ 2 = 239413729 by decide]
      exact ModularSum239413729_6494_15473.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15473 24359 6494 167680901
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15581 + 6262 * 1 = 21661 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15581, modularPower (15581 ^ 2) i 7780) % 15581 ^ 2 = 98783540 := by
      rw [show (15581 : ℕ) ^ 2 = 242767561 by decide]
      exact ModularSum242767561_7780_15581.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15581 21661 7780 98783540
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15733 + 6262 * 1 = 22481 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15733, modularPower (15733 ^ 2) i 12832) % 15733 ^ 2 = 214676785 := by
      rw [show (15733 : ℕ) ^ 2 = 247527289 by decide]
      exact ModularSum247527289_12832_15733.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15733 22481 12832 214676785
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15737 + 6262 * 2 = 24439 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15737, modularPower (15737 ^ 2) i 13118) % 15737 ^ 2 = 66268507 := by
      rw [show (15737 : ℕ) ^ 2 = 247653169 by decide]
      exact ModularSum247653169_13118_15737.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15737 24439 13118 66268507
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15859 + 6262 * 1 = 22501 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15859, modularPower (15859 ^ 2) i 9572) % 15859 ^ 2 = 214683283 := by
      rw [show (15859 : ℕ) ^ 2 = 251507881 by decide]
      exact ModularSum251507881_9572_15859.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15859 22501 9572 214683283
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15919 + 6262 * 1 = 21799 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15919, modularPower (15919 ^ 2) i 14366) % 15919 ^ 2 = 14677318 := by
      rw [show (15919 : ℕ) ^ 2 = 253414561 by decide]
      exact ModularSum253414561_14366_15919.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15919 21799 14366 14677318
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15937 + 6262 * 1 = 22073 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15937, modularPower (15937 ^ 2) i 14332) % 15937 ^ 2 = 62568662 := by
      rw [show (15937 : ℕ) ^ 2 = 253987969 by decide]
      exact ModularSum253987969_14332_15937.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15937 22073 14332 62568662
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 15991 + 6262 * 1 = 21377 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15991, modularPower (15991 ^ 2) i 15868) % 15991 ^ 2 = 135843545 := by
      rw [show (15991 : ℕ) ^ 2 = 255712081 by decide]
      exact ModularSum255712081_15868_15991.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15991 21377 15868 135843545
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16069 + 6262 * 1 = 21751 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16069, modularPower (16069 ^ 2) i 2006) % 16069 ^ 2 = 224821379 := by
      rw [show (16069 : ℕ) ^ 2 = 258212761 by decide]
      exact ModularSum258212761_2006_16069.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16069 21751 2006 224821379
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16111 + 6262 * 2 = 23167 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16111, modularPower (16111 ^ 2) i 8258) % 16111 ^ 2 = 131224095 := by
      rw [show (16111 : ℕ) ^ 2 = 259564321 by decide]
      exact ModularSum259564321_8258_16111.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16111 23167 8258 131224095
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16127 + 6262 * 1 = 21851 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16127, modularPower (16127 ^ 2) i 7574) % 16127 ^ 2 = 76393599 := by
      rw [show (16127 : ℕ) ^ 2 = 260080129 by decide]
      exact ModularSum260080129_7574_16127.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16127 21851 7574 76393599
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16217 + 6262 * 1 = 21817 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16217, modularPower (16217 ^ 2) i 3852) % 16217 ^ 2 = 52753901 := by
      rw [show (16217 : ℕ) ^ 2 = 262991089 by decide]
      exact ModularSum262991089_3852_16217.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16217 21817 3852 52753901
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16339 + 6262 * 1 = 20663 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16339, modularPower (16339 ^ 2) i 15406) % 16339 ^ 2 = 62137217 := by
      rw [show (16339 : ℕ) ^ 2 = 266962921 by decide]
      exact ModularSum266962921_15406_16339.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16339 20663 15406 62137217
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16369 + 6262 * 2 = 23873 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16369, modularPower (16369 ^ 2) i 11284) % 16369 ^ 2 = 218264246 := by
      rw [show (16369 : ℕ) ^ 2 = 267944161 by decide]
      exact ModularSum267944161_11284_16369.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16369 23873 11284 218264246
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16619 + 6262 * 1 = 21391 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16619, modularPower (16619 ^ 2) i 14132) % 16619 ^ 2 = 59678829 := by
      rw [show (16619 : ℕ) ^ 2 = 276191161 by decide]
      exact ModularSum276191161_14132_16619.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16619 21391 14132 59678829
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16699 + 6262 * 1 = 22391 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16699, modularPower (16699 ^ 2) i 5026) % 16699 ^ 2 = 50247291 := by
      rw [show (16699 : ℕ) ^ 2 = 278856601 by decide]
      exact ModularSum278856601_5026_16699.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16699 22391 5026 50247291
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 16879 + 6262 * 1 = 19927 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16879, modularPower (16879 ^ 2) i 6866) % 16879 ^ 2 = 184453712 := by
      rw [show (16879 : ℕ) ^ 2 = 284900641 by decide]
      exact ModularSum284900641_6866_16879.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16879 19927 6866 184453712
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17021 + 6262 * 1 = 20849 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17021, modularPower (17021 ^ 2) i 16864) % 17021 ^ 2 = 210907211 := by
      rw [show (17021 : ℕ) ^ 2 = 289714441 by decide]
      exact ModularSum289714441_16864_17021.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17021 20849 16864 210907211
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17047 + 6262 * 1 = 20707 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17047, modularPower (17047 ^ 2) i 1970) % 17047 ^ 2 = 270979112 := by
      rw [show (17047 : ℕ) ^ 2 = 290600209 by decide]
      exact ModularSum290600209_1970_17047.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17047 20707 1970 270979112
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17099 + 6262 * 1 = 21323 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17099, modularPower (17099 ^ 2) i 10566) % 17099 ^ 2 = 263991461 := by
      rw [show (17099 : ℕ) ^ 2 = 292375801 by decide]
      exact ModularSum292375801_10566_17099.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17099 21323 10566 263991461
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17291 + 6262 * 1 = 22541 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17291, modularPower (17291 ^ 2) i 1430) % 17291 ^ 2 = 70028550 := by
      rw [show (17291 : ℕ) ^ 2 = 298978681 by decide]
      exact ModularSum298978681_1430_17291.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17291 22541 1430 70028550
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17351 + 6262 * 1 = 19447 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17351, modularPower (17351 ^ 2) i 16908) % 17351 ^ 2 = 17507159 := by
      rw [show (17351 : ℕ) ^ 2 = 301057201 by decide]
      exact ModularSum301057201_16908_17351.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17351 19447 16908 17507159
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17449 + 6262 * 1 = 21397 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17449, modularPower (17449 ^ 2) i 8768) % 17449 ^ 2 = 55592514 := by
      rw [show (17449 : ℕ) ^ 2 = 304467601 by decide]
      exact ModularSum304467601_8768_17449.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17449 21397 8768 55592514
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17497 + 6262 * 1 = 21023 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17497, modularPower (17497 ^ 2) i 9646) % 17497 ^ 2 = 64283978 := by
      rw [show (17497 : ℕ) ^ 2 = 306145009 by decide]
      exact ModularSum306145009_9646_17497.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17497 21023 9646 64283978
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17609 + 6262 * 1 = 20773 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17609, modularPower (17609 ^ 2) i 13392) % 17609 ^ 2 = 71034706 := by
      rw [show (17609 : ℕ) ^ 2 = 310076881 by decide]
      exact ModularSum310076881_13392_17609.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17609 20773 13392 71034706
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17707 + 6262 * 1 = 21499 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17707, modularPower (17707 ^ 2) i 11810) % 17707 ^ 2 = 122054351 := by
      rw [show (17707 : ℕ) ^ 2 = 313537849 by decide]
      exact ModularSum313537849_11810_17707.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17707 21499 11810 122054351
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 17989 + 6262 * 1 = 19489 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17989, modularPower (17989 ^ 2) i 11024) % 17989 ^ 2 = 21298976 := by
      rw [show (17989 : ℕ) ^ 2 = 323604121 by decide]
      exact ModularSum323604121_11024_17989.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17989 19489 11024 21298976
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18043 + 6262 * 1 = 20897 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18043, modularPower (18043 ^ 2) i 1240) % 18043 ^ 2 = 194900486 := by
      rw [show (18043 : ℕ) ^ 2 = 325549849 by decide]
      exact ModularSum325549849_1240_18043.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18043 20897 1240 194900486
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18061 + 6262 * 1 = 20483 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18061, modularPower (18061 ^ 2) i 4846) % 18061 ^ 2 = 280758245 := by
      rw [show (18061 : ℕ) ^ 2 = 326199721 by decide]
      exact ModularSum326199721_4846_18061.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18061 20483 4846 280758245
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18127 + 6262 * 1 = 18743 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18127, modularPower (18127 ^ 2) i 3430) % 18127 ^ 2 = 142278823 := by
      rw [show (18127 : ℕ) ^ 2 = 328588129 by decide]
      exact ModularSum328588129_3430_18127.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18127 18743 3430 142278823
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18181 + 6262 * 1 = 18439 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18181, modularPower (18181 ^ 2) i 4094) % 18181 ^ 2 = 179046488 := by
      rw [show (18181 : ℕ) ^ 2 = 330548761 by decide]
      exact ModularSum330548761_4094_18181.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18181 18439 4094 179046488
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18311 + 6262 * 1 = 20717 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18311, modularPower (18311 ^ 2) i 5908) % 18311 ^ 2 = 204845157 := by
      rw [show (18311 : ℕ) ^ 2 = 335292721 by decide]
      exact ModularSum335292721_5908_18311.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18311 20717 5908 204845157
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18593 + 6262 * 1 = 19937 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18593, modularPower (18593 ^ 2) i 1556) % 18593 ^ 2 = 129537431 := by
      rw [show (18593 : ℕ) ^ 2 = 345699649 by decide]
      exact ModularSum345699649_1556_18593.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18593 19937 1556 129537431
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 18899 + 6262 * 1 = 20533 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18899, modularPower (18899 ^ 2) i 16184) % 18899 ^ 2 = 163646441 := by
      rw [show (18899 : ℕ) ^ 2 = 357172201 by decide]
      exact ModularSum357172201_16184_18899.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18899 20533 16184 163646441
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10427 19231 + 6262 * 1 = 19891 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19231, modularPower (19231 ^ 2) i 5390) % 19231 ^ 2 = 75347058 := by
      rw [show (19231 : ℕ) ^ 2 = 369831361 by decide]
      exact ModularSum369831361_5390_19231.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19231 19891 5390 75347058
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_392017013 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    392017013 ≤ q * r := by
  have hqlo : 10427 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10427 500485573 5973 6 335057861 392017013 primePairCandidates500485573
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage500485573 quartic_zero_three_prime_product_ge_335057861 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_392017013 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 392017013)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 392017013 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 392017013 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_392017013 hz

end OMA.A284760

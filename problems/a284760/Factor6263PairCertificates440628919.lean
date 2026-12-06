import Factor6263PairCertificates421229243
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [421229243, 440628919) with
-- screen_6263_prime_pairs.py 10831 440628919 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum120846049_7438_10993
import ModularSum121066009_5562_11003
import ModularSum122522761_854_11069
import ModularSum128165041_10144_11321
import ModularSum133425601_9100_11551
import ModularSum134490409_10266_11597
import ModularSum141538609_8372_11897
import ModularSum146724769_6830_12113
import ModularSum153784801_6758_12401
import ModularSum160098409_1336_12653
import ModularSum170276401_7034_13049
import ModularSum172948801_10546_13151
import ModularSum191241241_1434_13829
import ModularSum196812841_6214_14029
import ModularSum205836409_4880_14347
import ModularSum208253761_2024_14431
import ModularSum216060601_1510_14699
import ModularSum218951209_2296_14797
import ModularSum233692369_5240_15287
import ModularSum236882881_8258_15391
import ModularSum241087729_5668_15527
import ModularSum244891201_2864_15649
import ModularSum245831041_5336_15679
import ModularSum245956489_14528_15683
import ModularSum250177489_2074_15817
import ModularSum252206161_11878_15881
import ModularSum263185729_6030_16223
import ModularSum274465489_400_16567
import ModularSum285643801_16094_16901
import ModularSum290395681_890_17041
import ModularSum302168689_5972_17383
import ModularSum330912481_13108_18191
import ModularSum333756361_9644_18269
import ModularSum342361009_8956_18503
import ModularSum357701569_15082_18913
import ModularSum361342081_14566_19009
import ModularSum387971809_15362_19697
import ModularSum406465921_18476_20161
import ModularSum417425761_10378_20431
import ModularSum425473129_15284_20627

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 421229243 440628919 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 421229243 440628919 primePairCandidates592076615 =
      [(10993, 4), (11003, 4), (11069, 4), (11321, 4), (11551, 4), (11597, 4), (11897, 3), (12113,
       3), (12401, 3), (12653, 3), (13049, 3), (13151, 3), (13829, 3), (14029, 3), (14347, 3),
       (14431, 3), (14699, 2), (14797, 2), (15287, 2), (15391, 2), (15527, 2), (15649, 2), (15679,
       2), (15683, 2), (15817, 2), (15881, 2), (16223, 2), (16567, 2), (16901, 2), (17041, 2),
       (17383, 2), (18191, 1), (18269, 2), (18503, 2), (18913, 1), (19009, 1), (19697, 1), (20161,
       1), (20431, 1), (20627, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 10993 + 6262 * 4 = 38711 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10993, modularPower (10993 ^ 2) i 7438) % 10993 ^ 2 = 75620847 := by
      rw [show (10993 : ℕ) ^ 2 = 120846049 by decide]
      exact ModularSum120846049_7438_10993.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10993 38711 7438 75620847
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11003 + 6262 * 4 = 39229 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11003, modularPower (11003 ^ 2) i 5562) % 11003 ^ 2 = 31853685 := by
      rw [show (11003 : ℕ) ^ 2 = 121066009 by decide]
      exact ModularSum121066009_5562_11003.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11003 39229 5562 31853685
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11069 + 6262 * 4 = 38891 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11069, modularPower (11069 ^ 2) i 854) % 11069 ^ 2 = 112638144 := by
      rw [show (11069 : ℕ) ^ 2 = 122522761 by decide]
      exact ModularSum122522761_854_11069.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11069 38891 854 112638144
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11321 + 6262 * 4 = 37309 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11321, modularPower (11321 ^ 2) i 10144) % 11321 ^ 2 = 2784966 := by
      rw [show (11321 : ℕ) ^ 2 = 128165041 by decide]
      exact ModularSum128165041_10144_11321.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11321 37309 10144 2784966
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11551 + 6262 * 4 = 37781 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11551, modularPower (11551 ^ 2) i 9100) % 11551 ^ 2 = 40647969 := by
      rw [show (11551 : ℕ) ^ 2 = 133425601 by decide]
      exact ModularSum133425601_9100_11551.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11551 37781 9100 40647969
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11597 + 6262 * 4 = 36643 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11597, modularPower (11597 ^ 2) i 10266) % 11597 ^ 2 = 51235546 := by
      rw [show (11597 : ℕ) ^ 2 = 134490409 by decide]
      exact ModularSum134490409_10266_11597.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11597 36643 10266 51235546
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11897 + 6262 * 3 = 35809 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11897, modularPower (11897 ^ 2) i 8372) % 11897 ^ 2 = 131283395 := by
      rw [show (11897 : ℕ) ^ 2 = 141538609 by decide]
      exact ModularSum141538609_8372_11897.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11897 35809 8372 131283395
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12113 + 6262 * 3 = 35111 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12113, modularPower (12113 ^ 2) i 6830) % 12113 ^ 2 = 95280858 := by
      rw [show (12113 : ℕ) ^ 2 = 146724769 by decide]
      exact ModularSum146724769_6830_12113.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12113 35111 6830 95280858
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12401 + 6262 * 3 = 34847 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12401, modularPower (12401 ^ 2) i 6758) % 12401 ^ 2 = 62947476 := by
      rw [show (12401 : ℕ) ^ 2 = 153784801 by decide]
      exact ModularSum153784801_6758_12401.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12401 34847 6758 62947476
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12653 + 6262 * 3 = 33617 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12653, modularPower (12653 ^ 2) i 1336) % 12653 ^ 2 = 98921154 := by
      rw [show (12653 : ℕ) ^ 2 = 160098409 by decide]
      exact ModularSum160098409_1336_12653.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12653 33617 1336 98921154
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13049 + 6262 * 3 = 32843 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13049, modularPower (13049 ^ 2) i 7034) % 13049 ^ 2 = 164286910 := by
      rw [show (13049 : ℕ) ^ 2 = 170276401 by decide]
      exact ModularSum170276401_7034_13049.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13049 32843 7034 164286910
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13151 + 6262 * 3 = 33073 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13151, modularPower (13151 ^ 2) i 10546) % 13151 ^ 2 = 154866176 := by
      rw [show (13151 : ℕ) ^ 2 = 172948801 by decide]
      exact ModularSum172948801_10546_13151.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13151 33073 10546 154866176
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13829 + 6262 * 3 = 31063 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13829, modularPower (13829 ^ 2) i 1434) % 13829 ^ 2 = 72768198 := by
      rw [show (13829 : ℕ) ^ 2 = 191241241 by decide]
      exact ModularSum191241241_1434_13829.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13829 31063 1434 72768198
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14029 + 6262 * 3 = 30971 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14029, modularPower (14029 ^ 2) i 6214) % 14029 ^ 2 = 94008329 := by
      rw [show (14029 : ℕ) ^ 2 = 196812841 by decide]
      exact ModularSum196812841_6214_14029.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14029 30971 6214 94008329
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14347 + 6262 * 3 = 30271 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14347, modularPower (14347 ^ 2) i 4880) % 14347 ^ 2 = 143857369 := by
      rw [show (14347 : ℕ) ^ 2 = 205836409 by decide]
      exact ModularSum205836409_4880_14347.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14347 30271 4880 143857369
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14431 + 6262 * 3 = 30169 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14431, modularPower (14431 ^ 2) i 2024) % 14431 ^ 2 = 90395784 := by
      rw [show (14431 : ℕ) ^ 2 = 208253761 by decide]
      exact ModularSum208253761_2024_14431.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14431 30169 2024 90395784
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14699 + 6262 * 2 = 28657 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14699, modularPower (14699 ^ 2) i 1510) % 14699 ^ 2 = 197378172 := by
      rw [show (14699 : ℕ) ^ 2 = 216060601 by decide]
      exact ModularSum216060601_1510_14699.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14699 28657 1510 197378172
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14797 + 6262 * 2 = 28697 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14797, modularPower (14797 ^ 2) i 2296) % 14797 ^ 2 = 31162482 := by
      rw [show (14797 : ℕ) ^ 2 = 218951209 by decide]
      exact ModularSum218951209_2296_14797.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14797 28697 2296 31162482
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15287 + 6262 * 2 = 27583 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15287, modularPower (15287 ^ 2) i 5240) % 15287 ^ 2 = 20882042 := by
      rw [show (15287 : ℕ) ^ 2 = 233692369 by decide]
      exact ModularSum233692369_5240_15287.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15287 27583 5240 20882042
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15391 + 6262 * 2 = 28297 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15391, modularPower (15391 ^ 2) i 8258) % 15391 ^ 2 = 59209177 := by
      rw [show (15391 : ℕ) ^ 2 = 236882881 by decide]
      exact ModularSum236882881_8258_15391.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15391 28297 8258 59209177
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15527 + 6262 * 2 = 28031 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15527, modularPower (15527 ^ 2) i 5668) % 15527 ^ 2 = 4083601 := by
      rw [show (15527 : ℕ) ^ 2 = 241087729 by decide]
      exact ModularSum241087729_5668_15527.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15527 28031 5668 4083601
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15649 + 6262 * 2 = 27109 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15649, modularPower (15649 ^ 2) i 2864) % 15649 ^ 2 = 143391787 := by
      rw [show (15649 : ℕ) ^ 2 = 244891201 by decide]
      exact ModularSum244891201_2864_15649.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15649 27109 2864 143391787
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15679 + 6262 * 2 = 26881 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15679, modularPower (15679 ^ 2) i 5336) % 15679 ^ 2 = 144826923 := by
      rw [show (15679 : ℕ) ^ 2 = 245831041 by decide]
      exact ModularSum245831041_5336_15679.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15679 26881 5336 144826923
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15683 + 6262 * 2 = 27961 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15683, modularPower (15683 ^ 2) i 14528) % 15683 ^ 2 = 52161658 := by
      rw [show (15683 : ℕ) ^ 2 = 245956489 by decide]
      exact ModularSum245956489_14528_15683.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15683 27961 14528 52161658
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15817 + 6262 * 2 = 27059 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15817, modularPower (15817 ^ 2) i 2074) % 15817 ^ 2 = 96246445 := by
      rw [show (15817 : ℕ) ^ 2 = 250177489 by decide]
      exact ModularSum250177489_2074_15817.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15817 27059 2074 96246445
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15881 + 6262 * 2 = 27487 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15881, modularPower (15881 ^ 2) i 11878) % 15881 ^ 2 = 195923897 := by
      rw [show (15881 : ℕ) ^ 2 = 252206161 by decide]
      exact ModularSum252206161_11878_15881.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15881 27487 11878 195923897
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16223 + 6262 * 2 = 26713 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16223, modularPower (16223 ^ 2) i 6030) % 16223 ^ 2 = 19094471 := by
      rw [show (16223 : ℕ) ^ 2 = 263185729 by decide]
      exact ModularSum263185729_6030_16223.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16223 26713 6030 19094471
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16567 + 6262 * 2 = 25673 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16567, modularPower (16567 ^ 2) i 400) % 16567 ^ 2 = 252944956 := by
      rw [show (16567 : ℕ) ^ 2 = 274465489 by decide]
      exact ModularSum274465489_400_16567.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16567 25673 400 252944956
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16901 + 6262 * 2 = 25219 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16901, modularPower (16901 ^ 2) i 16094) % 16901 ^ 2 = 240636438 := by
      rw [show (16901 : ℕ) ^ 2 = 285643801 by decide]
      exact ModularSum285643801_16094_16901.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16901 25219 16094 240636438
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17041 + 6262 * 2 = 25771 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17041, modularPower (17041 ^ 2) i 890) % 17041 ^ 2 = 274854289 := by
      rw [show (17041 : ℕ) ^ 2 = 290395681 by decide]
      exact ModularSum290395681_890_17041.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17041 25771 890 274854289
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17383 + 6262 * 2 = 24943 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17383, modularPower (17383 ^ 2) i 5972) % 17383 ^ 2 = 181913095 := by
      rw [show (17383 : ℕ) ^ 2 = 302168689 by decide]
      exact ModularSum302168689_5972_17383.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17383 24943 5972 181913095
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18191 + 6262 * 1 = 23327 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18191, modularPower (18191 ^ 2) i 13108) % 18191 ^ 2 = 243522917 := by
      rw [show (18191 : ℕ) ^ 2 = 330912481 by decide]
      exact ModularSum330912481_13108_18191.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18191 23327 13108 243522917
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18269 + 6262 * 2 = 24109 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18269, modularPower (18269 ^ 2) i 9644) % 18269 ^ 2 = 240785420 := by
      rw [show (18269 : ℕ) ^ 2 = 333756361 by decide]
      exact ModularSum333756361_9644_18269.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18269 24109 9644 240785420
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18503 + 6262 * 2 = 23753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18503, modularPower (18503 ^ 2) i 8956) % 18503 ^ 2 = 219852646 := by
      rw [show (18503 : ℕ) ^ 2 = 342361009 by decide]
      exact ModularSum342361009_8956_18503.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18503 23753 8956 219852646
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18913 + 6262 * 1 = 23003 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18913, modularPower (18913 ^ 2) i 15082) % 18913 ^ 2 = 283505870 := by
      rw [show (18913 : ℕ) ^ 2 = 357701569 by decide]
      exact ModularSum357701569_15082_18913.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18913 23003 15082 283505870
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19009 + 6262 * 1 = 22367 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19009, modularPower (19009 ^ 2) i 14566) % 19009 ^ 2 = 57065018 := by
      rw [show (19009 : ℕ) ^ 2 = 361342081 by decide]
      exact ModularSum361342081_14566_19009.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19009 22367 14566 57065018
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19697 + 6262 * 1 = 21491 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19697, modularPower (19697 ^ 2) i 15362) % 19697 ^ 2 = 370973298 := by
      rw [show (19697 : ℕ) ^ 2 = 387971809 by decide]
      exact ModularSum387971809_15362_19697.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19697 21491 15362 370973298
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20161 + 6262 * 1 = 21193 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20161, modularPower (20161 ^ 2) i 18476) % 20161 ^ 2 = 394611253 := by
      rw [show (20161 : ℕ) ^ 2 = 406465921 by decide]
      exact ModularSum406465921_18476_20161.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20161 21193 18476 394611253
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20431 + 6262 * 1 = 21407 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20431, modularPower (20431 ^ 2) i 10378) % 20431 ^ 2 = 41005017 := by
      rw [show (20431 : ℕ) ^ 2 = 417425761 by decide]
      exact ModularSum417425761_10378_20431.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20431 21407 10378 41005017
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20627 + 6262 * 1 = 20747 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20627, modularPower (20627 ^ 2) i 15284) % 20627 ^ 2 = 223514172 := by
      rw [show (20627 : ℕ) ^ 2 = 425473129 by decide]
      exact ModularSum425473129_15284_20627.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20627 20747 15284 223514172
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_440628919 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    440628919 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 421229243 440628919 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_421229243 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_440628919 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 440628919)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 440628919 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 440628919 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_440628919 hz

end OMA.A284760

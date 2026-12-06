import Factor6263PairCertificates440628919
import Factor6263PairScreen592076615
import PrimeBatch10800
-- Generate modular sums for products in [440628919, 461049301) with
-- screen_6263_prime_pairs.py 10831 461049301 and generate_modular_sum.py
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum122036209_7922_11047
import ModularSum122832889_4048_11083
import ModularSum130942249_1856_11443
import ModularSum134954689_10954_11617
import ModularSum136632721_8056_11689
import ModularSum149842081_3968_12241
import ModularSum157979761_2838_12569
import ModularSum170641969_5476_13063
import ModularSum187607809_11656_13697
import ModularSum191296561_4886_13831
import ModularSum195972001_10622_13999
import ModularSum196252081_6050_14009
import ModularSum198443569_7890_14087
import ModularSum203946961_814_14281
import ModularSum207676921_38_14411
import ModularSum217828081_13394_14759
import ModularSum230219929_8398_15173
import ModularSum238486249_14470_15443
import ModularSum245580241_13016_15671
import ModularSum249229369_3410_15787
import ModularSum249734809_4100_15803
import ModularSum253223569_2470_15913
import ModularSum262213249_2982_16193
import ModularSum276191161_14558_16619
import ModularSum284900641_1300_16879
import ModularSum289918729_14806_17027
import ModularSum300017041_15094_17321
import ModularSum301334881_15740_17359
import ModularSum307616521_3994_17539
import ModularSum308037601_16214_17551
import ModularSum308810329_4594_17573
import ModularSum339996721_14230_18439
import ModularSum348606241_15478_18671
import ModularSum355661881_17824_18859
import ModularSum372528601_12966_19301
import ModularSum377408329_15180_19427
import ModularSum384042409_16450_19597
import ModularSum419389441_17344_20479
import ModularSum427703761_13946_20681
import ModularSum430936081_2524_20759

namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ pairCandidatesBetween 10831 440628919 461049301 primePairCandidates592076615) :
    let r := partnerAtLeast 10831 q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : pairCandidatesBetween 10831 440628919 461049301 primePairCandidates592076615 =
      [(11047, 4), (11083, 4), (11443, 4), (11617, 4), (11689, 4), (12241, 4), (12569, 4), (13063,
       3), (13697, 3), (13831, 3), (13999, 3), (14009, 3), (14087, 3), (14281, 3), (14411, 3),
       (14759, 3), (15173, 2), (15443, 2), (15671, 2), (15787, 2), (15803, 2), (15913, 2), (16193,
       2), (16619, 2), (16879, 2), (17027, 2), (17321, 2), (17359, 2), (17539, 2), (17551, 2),
       (17573, 2), (18439, 2), (18671, 2), (18859, 2), (19301, 1), (19427, 1), (19597, 1), (20479,
       1), (20681, 1), (20759, 1)] := by decide +kernel
  rw [hc] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : partnerAtLeast 10831 11047 + 6262 * 4 = 40351 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11047, modularPower (11047 ^ 2) i 7922) % 11047 ^ 2 = 53434339 := by
      rw [show (11047 : ℕ) ^ 2 = 122036209 by decide]
      exact ModularSum122036209_7922_11047.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11047 40351 7922 53434339
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11083 + 6262 * 4 = 40151 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11083, modularPower (11083 ^ 2) i 4048) % 11083 ^ 2 = 107571598 := by
      rw [show (11083 : ℕ) ^ 2 = 122832889 by decide]
      exact ModularSum122832889_4048_11083.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11083 40151 4048 107571598
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11443 + 6262 * 4 = 39301 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11443, modularPower (11443 ^ 2) i 1856) % 11443 ^ 2 = 130850705 := by
      rw [show (11443 : ℕ) ^ 2 = 130942249 by decide]
      exact ModularSum130942249_1856_11443.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11443 39301 1856 130850705
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11617 + 6262 * 4 = 38459 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11617, modularPower (11617 ^ 2) i 10954) % 11617 ^ 2 = 47467062 := by
      rw [show (11617 : ℕ) ^ 2 = 134954689 by decide]
      exact ModularSum134954689_10954_11617.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11617 38459 10954 47467062
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 11689 + 6262 * 4 = 38333 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11689, modularPower (11689 ^ 2) i 8056) % 11689 ^ 2 = 87562299 := by
      rw [show (11689 : ℕ) ^ 2 = 136632721 by decide]
      exact ModularSum136632721_8056_11689.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11689 38333 8056 87562299
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12241 + 6262 * 4 = 36277 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12241, modularPower (12241 ^ 2) i 3968) % 12241 ^ 2 = 37175917 := by
      rw [show (12241 : ℕ) ^ 2 = 149842081 by decide]
      exact ModularSum149842081_3968_12241.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12241 36277 3968 37175917
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 12569 + 6262 * 4 = 36671 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 12569, modularPower (12569 ^ 2) i 2838) % 12569 ^ 2 = 134337472 := by
      rw [show (12569 : ℕ) ^ 2 = 157979761 by decide]
      exact ModularSum157979761_2838_12569.residue
    exact not_quartic_zero_three_primes_of_middle_sum 12569 36671 2838 134337472
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13063 + 6262 * 3 = 34511 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13063, modularPower (13063 ^ 2) i 5476) % 13063 ^ 2 = 110460728 := by
      rw [show (13063 : ℕ) ^ 2 = 170641969 by decide]
      exact ModularSum170641969_5476_13063.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13063 34511 5476 110460728
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13697 + 6262 * 3 = 32909 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13697, modularPower (13697 ^ 2) i 11656) % 13697 ^ 2 = 29037640 := by
      rw [show (13697 : ℕ) ^ 2 = 187607809 by decide]
      exact ModularSum187607809_11656_13697.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13697 32909 11656 29037640
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13831 + 6262 * 3 = 32563 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13831, modularPower (13831 ^ 2) i 4886) % 13831 ^ 2 = 89099302 := by
      rw [show (13831 : ℕ) ^ 2 = 191296561 by decide]
      exact ModularSum191296561_4886_13831.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13831 32563 4886 89099302
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 13999 + 6262 * 3 = 32917 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 13999, modularPower (13999 ^ 2) i 10622) % 13999 ^ 2 = 97629026 := by
      rw [show (13999 : ℕ) ^ 2 = 195972001 by decide]
      exact ModularSum195972001_10622_13999.residue
    exact not_quartic_zero_three_primes_of_middle_sum 13999 32917 10622 97629026
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14009 + 6262 * 3 = 32611 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14009, modularPower (14009 ^ 2) i 6050) % 14009 ^ 2 = 141841125 := by
      rw [show (14009 : ℕ) ^ 2 = 196252081 by decide]
      exact ModularSum196252081_6050_14009.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14009 32611 6050 141841125
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14087 + 6262 * 3 = 31873 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14087, modularPower (14087 ^ 2) i 7890) % 14087 ^ 2 = 662089 := by
      rw [show (14087 : ℕ) ^ 2 = 198443569 by decide]
      exact ModularSum198443569_7890_14087.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14087 31873 7890 662089
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14281 + 6262 * 3 = 31319 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14281, modularPower (14281 ^ 2) i 814) % 14281 ^ 2 = 157590835 := by
      rw [show (14281 : ℕ) ^ 2 = 203946961 by decide]
      exact ModularSum203946961_814_14281.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14281 31319 814 157590835
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14411 + 6262 * 3 = 31627 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14411, modularPower (14411 ^ 2) i 38) % 14411 ^ 2 = 101756071 := by
      rw [show (14411 : ℕ) ^ 2 = 207676921 by decide]
      exact ModularSum207676921_38_14411.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14411 31627 38 101756071
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 14759 + 6262 * 3 = 29947 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 14759, modularPower (14759 ^ 2) i 13394) % 14759 ^ 2 = 196132351 := by
      rw [show (14759 : ℕ) ^ 2 = 217828081 by decide]
      exact ModularSum217828081_13394_14759.residue
    exact not_quartic_zero_three_primes_of_middle_sum 14759 29947 13394 196132351
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15173 + 6262 * 2 = 29231 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15173, modularPower (15173 ^ 2) i 8398) % 15173 ^ 2 = 9907969 := by
      rw [show (15173 : ℕ) ^ 2 = 230219929 by decide]
      exact ModularSum230219929_8398_15173.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15173 29231 8398 9907969
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15443 + 6262 * 2 = 29153 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15443, modularPower (15443 ^ 2) i 14470) % 15443 ^ 2 = 95345082 := by
      rw [show (15443 : ℕ) ^ 2 = 238486249 by decide]
      exact ModularSum238486249_14470_15443.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15443 29153 14470 95345082
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15671 + 6262 * 2 = 29363 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15671, modularPower (15671 ^ 2) i 13016) % 15671 ^ 2 = 179589660 := by
      rw [show (15671 : ℕ) ^ 2 = 245580241 by decide]
      exact ModularSum245580241_13016_15671.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15671 29363 13016 179589660
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15787 + 6262 * 2 = 27943 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15787, modularPower (15787 ^ 2) i 3410) % 15787 ^ 2 = 72604413 := by
      rw [show (15787 : ℕ) ^ 2 = 249229369 by decide]
      exact ModularSum249229369_3410_15787.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15787 27943 3410 72604413
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15803 + 6262 * 2 = 28307 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15803, modularPower (15803 ^ 2) i 4100) % 15803 ^ 2 = 174907604 := by
      rw [show (15803 : ℕ) ^ 2 = 249734809 by decide]
      exact ModularSum249734809_4100_15803.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15803 28307 4100 174907604
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 15913 + 6262 * 2 = 27767 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 15913, modularPower (15913 ^ 2) i 2470) % 15913 ^ 2 = 68378161 := by
      rw [show (15913 : ℕ) ^ 2 = 253223569 by decide]
      exact ModularSum253223569_2470_15913.residue
    exact not_quartic_zero_three_primes_of_middle_sum 15913 27767 2470 68378161
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16193 + 6262 * 2 = 28447 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16193, modularPower (16193 ^ 2) i 2982) % 16193 ^ 2 = 179369861 := by
      rw [show (16193 : ℕ) ^ 2 = 262213249 by decide]
      exact ModularSum262213249_2982_16193.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16193 28447 2982 179369861
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16619 + 6262 * 2 = 27653 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16619, modularPower (16619 ^ 2) i 14558) % 16619 ^ 2 = 74370025 := by
      rw [show (16619 : ℕ) ^ 2 = 276191161 by decide]
      exact ModularSum276191161_14558_16619.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16619 27653 14558 74370025
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 16879 + 6262 * 2 = 26189 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 16879, modularPower (16879 ^ 2) i 1300) % 16879 ^ 2 = 274773241 := by
      rw [show (16879 : ℕ) ^ 2 = 284900641 by decide]
      exact ModularSum284900641_1300_16879.residue
    exact not_quartic_zero_three_primes_of_middle_sum 16879 26189 1300 274773241
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17027 + 6262 * 2 = 26641 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17027, modularPower (17027 ^ 2) i 14806) % 17027 ^ 2 = 289816567 := by
      rw [show (17027 : ℕ) ^ 2 = 289918729 by decide]
      exact ModularSum289918729_14806_17027.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17027 26641 14806 289816567
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17321 + 6262 * 2 = 25439 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17321, modularPower (17321 ^ 2) i 15094) % 17321 ^ 2 = 295686791 := by
      rw [show (17321 : ℕ) ^ 2 = 300017041 by decide]
      exact ModularSum300017041_15094_17321.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17321 25439 15094 295686791
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17359 + 6262 * 2 = 25603 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17359, modularPower (17359 ^ 2) i 15740) % 17359 ^ 2 = 29232556 := by
      rw [show (17359 : ℕ) ^ 2 = 301334881 by decide]
      exact ModularSum301334881_15740_17359.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17359 25603 15740 29232556
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17539 + 6262 * 2 = 25889 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17539, modularPower (17539 ^ 2) i 3994) % 17539 ^ 2 = 79591982 := by
      rw [show (17539 : ℕ) ^ 2 = 307616521 by decide]
      exact ModularSum307616521_3994_17539.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17539 25889 3994 79591982
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17551 + 6262 * 2 = 25309 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17551, modularPower (17551 ^ 2) i 16214) % 17551 ^ 2 = 179213261 := by
      rw [show (17551 : ℕ) ^ 2 = 308037601 by decide]
      exact ModularSum308037601_16214_17551.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17551 25309 16214 179213261
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 17573 + 6262 * 2 = 25799 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 17573, modularPower (17573 ^ 2) i 4594) % 17573 ^ 2 = 183760861 := by
      rw [show (17573 : ℕ) ^ 2 = 308810329 by decide]
      exact ModularSum308810329_4594_17573.residue
    exact not_quartic_zero_three_primes_of_middle_sum 17573 25799 4594 183760861
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18439 + 6262 * 2 = 24443 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18439, modularPower (18439 ^ 2) i 14230) % 18439 ^ 2 = 40989897 := by
      rw [show (18439 : ℕ) ^ 2 = 339996721 by decide]
      exact ModularSum339996721_14230_18439.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18439 24443 14230 40989897
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18671 + 6262 * 2 = 23767 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18671, modularPower (18671 ^ 2) i 15478) % 18671 ^ 2 = 56274394 := by
      rw [show (18671 : ℕ) ^ 2 = 348606241 by decide]
      exact ModularSum348606241_15478_18671.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18671 23767 15478 56274394
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 18859 + 6262 * 2 = 23549 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 18859, modularPower (18859 ^ 2) i 17824) % 18859 ^ 2 = 165940341 := by
      rw [show (18859 : ℕ) ^ 2 = 355661881 by decide]
      exact ModularSum355661881_17824_18859.residue
    exact not_quartic_zero_three_primes_of_middle_sum 18859 23549 17824 165940341
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19301 + 6262 * 1 = 22963 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19301, modularPower (19301 ^ 2) i 12966) % 19301 ^ 2 = 14919673 := by
      rw [show (19301 : ℕ) ^ 2 = 372528601 by decide]
      exact ModularSum372528601_12966_19301.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19301 22963 12966 14919673
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19427 + 6262 * 1 = 23197 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19427, modularPower (19427 ^ 2) i 15180) % 19427 ^ 2 = 241982712 := by
      rw [show (19427 : ℕ) ^ 2 = 377408329 by decide]
      exact ModularSum377408329_15180_19427.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19427 23197 15180 241982712
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 19597 + 6262 * 1 = 22643 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 19597, modularPower (19597 ^ 2) i 16450) % 19597 ^ 2 = 378966786 := by
      rw [show (19597 : ℕ) ^ 2 = 384042409 by decide]
      exact ModularSum384042409_16450_19597.residue
    exact not_quartic_zero_three_primes_of_middle_sum 19597 22643 16450 378966786
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20479 + 6262 * 1 = 21599 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20479, modularPower (20479 ^ 2) i 17344) % 20479 ^ 2 = 18205831 := by
      rw [show (20479 : ℕ) ^ 2 = 419389441 by decide]
      exact ModularSum419389441_17344_20479.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20479 21599 17344 18205831
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20681 + 6262 * 1 = 22003 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20681, modularPower (20681 ^ 2) i 13946) % 20681 ^ 2 = 38342574 := by
      rw [show (20681 : ℕ) ^ 2 = 427703761 by decide]
      exact ModularSum427703761_13946_20681.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20681 22003 13946 38342574
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAtLeast 10831 20759 + 6262 * 1 = 21587 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 20759, modularPower (20759 ^ 2) i 2524) % 20759 ^ 2 = 243253962 := by
      rw [show (20759 : ℕ) ^ 2 = 430936081 by decide]
      exact ModularSum430936081_2524_20759.residue
    exact not_quartic_zero_three_primes_of_middle_sum 20759 21587 2524 243253962
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_461049301 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    461049301 ≤ q * r := by
  have hqlo : 10831 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    10831 592076615 6751 7 440628919 461049301 primePairCandidates592076615
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage592076615 quartic_zero_three_prime_product_ge_440628919 candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_461049301 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 461049301)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 461049301 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 461049301 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_461049301 hz

end OMA.A284760

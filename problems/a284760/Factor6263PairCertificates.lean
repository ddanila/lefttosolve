import Factor6263PairScreen
-- Generate each modular sum from the rows printed by
-- screen_6263_prime_pairs.py 9203 142324395, using generate_modular_sum.py
-- with --block-size 1024 --blocks-per-module 4.
import ModularSum85692049_874_9257
import ModularSum88981489_1838_9433
import ModularSum89056969_7938_9437
import ModularSum89548369_5114_9463
import ModularSum89624089_740_9467
import ModularSum89851441_9288_9479
import ModularSum91910569_3576_9587
import ModularSum93334921_6770_9661
import ModularSum95433361_940_9769
import ModularSum96373489_848_9817
import ModularSum96687889_8042_9833
import ModularSum97042201_608_9851
import ModularSum97673689_2408_9883
import ModularSum98148649_872_9907
import ModularSum98982601_3124_9949
import ModularSum99341089_8638_9967
import ModularSum100140049_1176_10007
import ModularSum101223721_7260_10061
import ModularSum102799321_5194_10139
import ModularSum103042801_5354_10151
import ModularSum103205281_7874_10159
import ModularSum105001009_9912_10247
import ModularSum106523041_784_10321
import ModularSum106853569_8282_10337
import ModularSum109767529_4838_10477
import ModularSum109977169_3684_10487
import ModularSum112508449_10456_10607
import ModularSum115111441_3748_10729
import ModularSum115197289_2736_10733
import ModularSum120406729_2650_10973
import ModularSum126405049_1618_11243
import ModularSum127215841_9550_11279
import ModularSum127667401_4774_11299
namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q : ℕ) (hm : q ∈ primePairSmallerCandidates142324395) :
    let r := partnerAbove9203 q
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  simp [primePairSmallerCandidates142324395] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : partnerAbove9203 9257 = 14779 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9257, modularPower (9257 ^ 2) i 874) % 9257 ^ 2 = 20467227 := by
      rw [show (9257 : ℕ) ^ 2 = 85692049 by decide]
      exact ModularSum85692049_874_9257.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9257 14779 874 20467227
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9433 = 11119 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9433, modularPower (9433 ^ 2) i 1838) % 9433 ^ 2 = 83689576 := by
      rw [show (9433 : ℕ) ^ 2 = 88981489 by decide]
      exact ModularSum88981489_1838_9433.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9433 11119 1838 83689576
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9437 = 14947 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9437, modularPower (9437 ^ 2) i 7938) % 9437 ^ 2 = 52177173 := by
      rw [show (9437 : ℕ) ^ 2 = 89056969 by decide]
      exact ModularSum89056969_7938_9437.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9437 14947 7938 52177173
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9463 = 13063 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9463, modularPower (9463 ^ 2) i 5114) % 9463 ^ 2 = 84040903 := by
      rw [show (9463 : ℕ) ^ 2 = 89548369 by decide]
      exact ModularSum89548369_5114_9463.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9463 13063 5114 84040903
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9467 = 9649 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9467, modularPower (9467 ^ 2) i 740) % 9467 ^ 2 = 48480507 := by
      rw [show (9467 : ℕ) ^ 2 = 89624089 by decide]
      exact ModularSum89624089_740_9467.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9467 9649 740 48480507
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9479 = 14419 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9479, modularPower (9479 ^ 2) i 9288) % 9479 ^ 2 = 57983043 := by
      rw [show (9479 : ℕ) ^ 2 = 89851441 by decide]
      exact ModularSum89851441_9288_9479.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9479 14419 9288 57983043
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9587 = 10459 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9587, modularPower (9587 ^ 2) i 3576) % 9587 ^ 2 = 38539740 := by
      rw [show (9587 : ℕ) ^ 2 = 91910569 by decide]
      exact ModularSum91910569_3576_9587.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9587 10459 3576 38539740
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9661 = 9931 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9661, modularPower (9661 ^ 2) i 6770) % 9661 ^ 2 = 37146545 := by
      rw [show (9661 : ℕ) ^ 2 = 93334921 by decide]
      exact ModularSum93334921_6770_9661.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9661 9931 6770 37146545
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9769 = 12641 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9769, modularPower (9769 ^ 2) i 940) % 9769 ^ 2 = 42915217 := by
      rw [show (9769 : ℕ) ^ 2 = 95433361 by decide]
      exact ModularSum95433361_940_9769.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9769 12641 940 42915217
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9817 = 12037 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9817, modularPower (9817 ^ 2) i 848) % 9817 ^ 2 = 23521532 := by
      rw [show (9817 : ℕ) ^ 2 = 96373489 by decide]
      exact ModularSum96373489_848_9817.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9817 12037 848 23521532
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9833 = 11827 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9833, modularPower (9833 ^ 2) i 8042) % 9833 ^ 2 = 73098522 := by
      rw [show (9833 : ℕ) ^ 2 = 96687889 by decide]
      exact ModularSum96687889_8042_9833.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9833 11827 8042 73098522
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9851 = 12497 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9851, modularPower (9851 ^ 2) i 608) % 9851 ^ 2 = 30991246 := by
      rw [show (9851 : ℕ) ^ 2 = 97042201 by decide]
      exact ModularSum97042201_608_9851.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9851 12497 608 30991246
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9883 = 12601 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9883, modularPower (9883 ^ 2) i 2408) % 9883 ^ 2 = 71513388 := by
      rw [show (9883 : ℕ) ^ 2 = 97673689 by decide]
      exact ModularSum97673689_2408_9883.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9883 12601 2408 71513388
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9907 = 10039 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9907, modularPower (9907 ^ 2) i 872) % 9907 ^ 2 = 14820872 := by
      rw [show (9907 : ℕ) ^ 2 = 98148649 by decide]
      exact ModularSum98148649_872_9907.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9907 10039 872 14820872
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9949 = 12941 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9949, modularPower (9949 ^ 2) i 3124) % 9949 ^ 2 = 33707212 := by
      rw [show (9949 : ℕ) ^ 2 = 98982601 by decide]
      exact ModularSum98982601_3124_9949.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9949 12941 3124 33707212
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 9967 = 12437 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 9967, modularPower (9967 ^ 2) i 8638) % 9967 ^ 2 = 21149974 := by
      rw [show (9967 : ℕ) ^ 2 = 99341089 by decide]
      exact ModularSum99341089_8638_9967.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9967 12437 8638 21149974
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10007 = 12973 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10007, modularPower (10007 ^ 2) i 1176) % 10007 ^ 2 = 97378117 := by
      rw [show (10007 : ℕ) ^ 2 = 100140049 by decide]
      exact ModularSum100140049_1176_10007.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10007 12973 1176 97378117
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10061 = 13921 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10061, modularPower (10061 ^ 2) i 7260) % 10061 ^ 2 = 76030977 := by
      rw [show (10061 : ℕ) ^ 2 = 101223721 by decide]
      exact ModularSum101223721_7260_10061.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10061 13921 7260 76030977
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10139 = 12541 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10139, modularPower (10139 ^ 2) i 5194) % 10139 ^ 2 = 27709887 := by
      rw [show (10139 : ℕ) ^ 2 = 102799321 by decide]
      exact ModularSum102799321_5194_10139.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10139 12541 5194 27709887
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10151 = 12739 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10151, modularPower (10151 ^ 2) i 5354) % 10151 ^ 2 = 29427749 := by
      rw [show (10151 : ℕ) ^ 2 = 103042801 by decide]
      exact ModularSum103042801_5354_10151.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10151 12739 5354 29427749
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10159 = 13309 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10159, modularPower (10159 ^ 2) i 7874) % 10159 ^ 2 = 49951803 := by
      rw [show (10159 : ℕ) ^ 2 = 103205281 by decide]
      exact ModularSum103205281_7874_10159.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10159 13309 7874 49951803
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10247 = 11131 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10247, modularPower (10247 ^ 2) i 9912) % 10247 ^ 2 = 48591274 := by
      rw [show (10247 : ℕ) ^ 2 = 105001009 by decide]
      exact ModularSum105001009_9912_10247.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10247 11131 9912 48591274
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10321 = 10709 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10321, modularPower (10321 ^ 2) i 784) % 10321 ^ 2 = 79254959 := by
      rw [show (10321 : ℕ) ^ 2 = 106523041 by decide]
      exact ModularSum106523041_784_10321.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10321 10709 784 79254959
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10337 = 12491 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10337, modularPower (10337 ^ 2) i 8282) % 10337 ^ 2 = 79408834 := by
      rw [show (10337 : ℕ) ^ 2 = 106853569 by decide]
      exact ModularSum106853569_8282_10337.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10337 12491 8282 79408834
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10477 = 11467 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10477, modularPower (10477 ^ 2) i 4838) % 10477 ^ 2 = 74082867 := by
      rw [show (10477 : ℕ) ^ 2 = 109767529 by decide]
      exact ModularSum109767529_4838_10477.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10477 11467 4838 74082867
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10487 = 11677 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10487, modularPower (10487 ^ 2) i 3684) % 10487 ^ 2 = 35299242 := by
      rw [show (10487 : ℕ) ^ 2 = 109977169 by decide]
      exact ModularSum109977169_3684_10487.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10487 11677 3684 35299242
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10607 = 10987 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10607, modularPower (10607 ^ 2) i 10456) % 10607 ^ 2 = 53035000 := by
      rw [show (10607 : ℕ) ^ 2 = 112508449 by decide]
      exact ModularSum112508449_10456_10607.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10607 10987 10456 53035000
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10729 = 11657 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10729, modularPower (10729 ^ 2) i 3748) % 10729 ^ 2 = 46027410 := by
      rw [show (10729 : ℕ) ^ 2 = 115111441 by decide]
      exact ModularSum115111441_3748_10729.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10729 11657 3748 46027410
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10733 = 10753 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10733, modularPower (10733 ^ 2) i 2736) % 10733 ^ 2 = 106417695 := by
      rw [show (10733 : ℕ) ^ 2 = 115197289 by decide]
      exact ModularSum115197289_2736_10733.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10733 10753 2736 106417695
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 10973 = 12211 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 10973, modularPower (10973 ^ 2) i 2650) % 10973 ^ 2 = 44594272 := by
      rw [show (10973 : ℕ) ^ 2 = 120406729 by decide]
      exact ModularSum120406729_2650_10973.residue
    exact not_quartic_zero_three_primes_of_middle_sum 10973 12211 2650 44594272
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 11243 = 12409 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11243, modularPower (11243 ^ 2) i 1618) % 11243 ^ 2 = 119929081 := by
      rw [show (11243 : ℕ) ^ 2 = 126405049 by decide]
      exact ModularSum126405049_1618_11243.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11243 12409 1618 119929081
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 11279 = 11953 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11279, modularPower (11279 ^ 2) i 9550) % 11279 ^ 2 = 39634406 := by
      rw [show (11279 : ℕ) ^ 2 = 127215841 by decide]
      exact ModularSum127215841_9550_11279.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11279 11953 9550 39634406
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  · have he : partnerAbove9203 11299 = 11867 := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range 11299, modularPower (11299 ^ 2) i 4774) % 11299 ^ 2 = 107679470 := by
      rw [show (11299 : ℕ) ^ 2 = 127667401 by decide]
      exact ModularSum127667401_4774_11299.residue
    exact not_quartic_zero_three_primes_of_middle_sum 11299 11867 4774 107679470
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-- All 33 certified square residues exclude the full bounded prime-pair window. -/
theorem quartic_zero_three_prime_product_ge_142324395 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    142324395 ≤ q * r :=
  quartic_zero_three_prime_product_ge_142324395_of_candidates_excluded candidatesExcluded
    q r hq hr hqr hqne hrne hn ho hz

/-- Below the resulting product cutoff, the cofactor of 6263 must be prime. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_142324395 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 142324395)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 142324395 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 142324395 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_142324395 hz

end OMA.A284760

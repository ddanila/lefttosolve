import Factor6263Million
import PrimeBatch2203
-- Generate each BernoulliMod dependency with generate_bernoulli_certificate.py PRIME 6260 OUTPUT.
import BernoulliMod1005209_6260
import BernoulliMod1042781_6260
import BernoulliMod1080353_6260
import BernoulliMod1099139_6260
import BernoulliMod1186807_6260
import BernoulliMod1249427_6260
import BernoulliMod1268213_6260
import BernoulliMod1280737_6260
import BernoulliMod1324571_6260
import BernoulliMod1355881_6260
import BernoulliMod1393453_6260
import BernoulliMod1412239_6260
import BernoulliMod1437287_6260
import BernoulliMod1474859_6260
import BernoulliMod1487383_6260
import BernoulliMod1512431_6260
import BernoulliMod1531217_6260
import BernoulliMod1543741_6260
import BernoulliMod1562527_6260
import BernoulliMod1600099_6260
import BernoulliMod1625147_6260
import BernoulliMod1694029_6260
import BernoulliMod1737863_6260
import BernoulliMod1825531_6260
import BernoulliMod1844317_6260
import BernoulliMod1881889_6260
import BernoulliMod1888151_6260
import BernoulliMod1919461_6260
import BernoulliMod1975819_6260
import BernoulliMod2013391_6260
import BernoulliMod2050963_6260
import BernoulliMod2094797_6260
import BernoulliMod2107321_6260
import BernoulliMod2113583_6260
import BernoulliMod2144893_6260
import BernoulliMod2169941_6260
import BernoulliMod2238823_6260
import BernoulliMod2257609_6260
import BernoulliMod2313967_6260
import BernoulliMod2357801_6260
import BernoulliMod2395373_6260
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

private def testedCofactors : List ℕ :=
  [1005209, 1042781, 1080353, 1099139, 1186807, 1249427, 1268213,
   1280737, 1324571, 1355881, 1393453, 1412239, 1437287, 1474859,
   1487383, 1512431, 1531217, 1543741, 1562527, 1600099, 1625147,
   1694029, 1737863, 1825531, 1844317, 1881889, 1888151, 1919461,
   1975819, 2013391, 2050963, 2094797,
   2107321, 2113583, 2144893, 2169941, 2238823, 2257609, 2313967,
   2357801, 2395373]

set_option maxHeartbeats 0 in
theorem testedCofactors_complete (i : Fin 240)
    (hp : (3289 + 6262 * (160 + i.val)).Prime) :
    3289 + 6262 * (160 + i.val) ∈ testedCofactors := by
  fin_cases i <;> first | decide | norm_num at hp


private theorem testedCofactors_not_dvd (q : ℕ) (hq : q ∈ testedCofactors) :
    ¬ (q : ℤ) ∣ (bernoulli 6260).num := by
  simp only [testedCofactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BernoulliMod1005209_6260.not_dvd
  · exact BernoulliMod1042781_6260.not_dvd
  · exact BernoulliMod1080353_6260.not_dvd
  · exact BernoulliMod1099139_6260.not_dvd
  · exact BernoulliMod1186807_6260.not_dvd
  · exact BernoulliMod1249427_6260.not_dvd
  · exact BernoulliMod1268213_6260.not_dvd
  · exact BernoulliMod1280737_6260.not_dvd
  · exact BernoulliMod1324571_6260.not_dvd
  · exact BernoulliMod1355881_6260.not_dvd
  · exact BernoulliMod1393453_6260.not_dvd
  · exact BernoulliMod1412239_6260.not_dvd
  · exact BernoulliMod1437287_6260.not_dvd
  · exact BernoulliMod1474859_6260.not_dvd
  · exact BernoulliMod1487383_6260.not_dvd
  · exact BernoulliMod1512431_6260.not_dvd
  · exact BernoulliMod1531217_6260.not_dvd
  · exact BernoulliMod1543741_6260.not_dvd
  · exact BernoulliMod1562527_6260.not_dvd
  · exact BernoulliMod1600099_6260.not_dvd
  · exact BernoulliMod1625147_6260.not_dvd
  · exact BernoulliMod1694029_6260.not_dvd
  · exact BernoulliMod1737863_6260.not_dvd
  · exact BernoulliMod1825531_6260.not_dvd
  · exact BernoulliMod1844317_6260.not_dvd
  · exact BernoulliMod1881889_6260.not_dvd
  · exact BernoulliMod1888151_6260.not_dvd
  · exact BernoulliMod1919461_6260.not_dvd
  · exact BernoulliMod1975819_6260.not_dvd
  · exact BernoulliMod2013391_6260.not_dvd
  · exact BernoulliMod2050963_6260.not_dvd
  · exact BernoulliMod2094797_6260.not_dvd
  · exact BernoulliMod2107321_6260.not_dvd
  · exact BernoulliMod2113583_6260.not_dvd
  · exact BernoulliMod2144893_6260.not_dvd
  · exact BernoulliMod2169941_6260.not_dvd
  · exact BernoulliMod2238823_6260.not_dvd
  · exact BernoulliMod2257609_6260.not_dvd
  · exact BernoulliMod2313967_6260.not_dvd
  · exact BernoulliMod2357801_6260.not_dvd
  · exact BernoulliMod2395373_6260.not_dvd

set_option maxRecDepth 8192 in
/-- The Bernoulli certificates exclude all remaining admissible prime
cofactors below 2508089. -/
theorem not_quartic_zero_of_composite_with_6263_lt_2508089_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 2508089) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hsmall : n < 6263 * 1005209
  · exact not_quartic_zero_of_composite_with_6263_lt_1005209_mul n hn ho hcomp hfactor hsmall
  intro hd
  have hexclude (p : ℕ) (hprime : p.Prime) (hp : 5 ≤ p) (hplt : p < 2204)
      (hpn : p ∣ n) : ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
    let : Fact p.Prime := ⟨hprime⟩
    exact not_quartic_zero_of_prime_dvd_up_to_2203 n p hn ho hp (by omega) hpn
  obtain ⟨q, hqlt, rfl, hqprime, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor_with n 2508089 2204 hn ho hcomp hfactor hbound
      (by decide) hexclude hd
  have hqlb : 1005209 ≤ q := by
    by_contra! h
    exact hsmall (Nat.mul_lt_mul_of_pos_left h (by decide))
  have hqmod : q % 6262 = 3289 := hqclass
  have hqeq : 3289 + 6262 * (q / 6262) = q := by
    rw [← hqmod]
    exact Nat.mod_add_div _ _
  let i : Fin 240 := ⟨q / 6262 - 160, by omega⟩
  have hi : 3289 + 6262 * (160 + i.val) = q := by
    dsimp [i]
    rw [show 160 + (q / 6262 - 160) = q / 6262 by omega, hqeq]
  have hp : (3289 + 6262 * (160 + i.val)).Prime := hi.symm ▸ hqprime
  have hm := testedCofactors_complete i hp
  rw [hi] at hm
  have hnum := cofactor_bernoulli_num_dvd_of_quartic_zero 6263 q
    (by decide) hqprime (by omega) (by decide) hd
  exact testedCofactors_not_dvd q hm hnum

theorem not_quartic_zero_of_composite_with_6263_lt_2107321_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 2107321) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) :=
  not_quartic_zero_of_composite_with_6263_lt_2508089_mul n hn ho hcomp hfactor
    (hbound.trans (by decide))

theorem not_quartic_zero_of_composite_with_6263_lt_2013391_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 2013391) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) :=
  not_quartic_zero_of_composite_with_6263_lt_2508089_mul n hn ho hcomp hfactor
    (hbound.trans (by decide))

end OMA.A284760

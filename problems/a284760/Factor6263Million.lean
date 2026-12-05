import Factor6263Fourth
-- Generate each BernoulliMod dependency with generate_bernoulli_certificate.py PRIME 6260 OUTPUT.
import BernoulliMod253769_6260
import BernoulliMod266293_6260
import BernoulliMod285079_6260
import BernoulliMod310127_6260
import BernoulliMod360223_6260
import BernoulliMod379009_6260
import BernoulliMod472939_6260
import BernoulliMod479201_6260
import BernoulliMod548083_6260
import BernoulliMod604441_6260
import BernoulliMod610703_6260
import BernoulliMod642013_6260
import BernoulliMod660799_6260
import BernoulliMod698371_6260
import BernoulliMod792301_6260
import BernoulliMod854921_6260
import BernoulliMod873707_6260
import BernoulliMod998947_6260
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

def cofactor6263BelowMillion : List ℕ :=
  [253769, 266293, 285079, 310127, 360223, 379009, 472939, 479201, 548083,
    604441, 610703, 642013, 660799, 698371, 792301, 854921, 873707, 998947]

set_option maxHeartbeats 0 in
theorem cofactor6263BelowMillion_complete (i : Fin 120)
    (hp : (3289 + 6262 * (40 + i.val)).Prime) :
    3289 + 6262 * (40 + i.val) ∈ cofactor6263BelowMillion := by
  fin_cases i <;> first | decide | norm_num at hp


private theorem cofactor6263BelowMillion_not_dvd (q : ℕ) (hq : q ∈ cofactor6263BelowMillion) :
    ¬ (q : ℤ) ∣ (bernoulli 6260).num := by
  simp only [cofactor6263BelowMillion, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BernoulliMod253769_6260.not_dvd
  · exact BernoulliMod266293_6260.not_dvd
  · exact BernoulliMod285079_6260.not_dvd
  · exact BernoulliMod310127_6260.not_dvd
  · exact BernoulliMod360223_6260.not_dvd
  · exact BernoulliMod379009_6260.not_dvd
  · exact BernoulliMod472939_6260.not_dvd
  · exact BernoulliMod479201_6260.not_dvd
  · exact BernoulliMod548083_6260.not_dvd
  · exact BernoulliMod604441_6260.not_dvd
  · exact BernoulliMod610703_6260.not_dvd
  · exact BernoulliMod642013_6260.not_dvd
  · exact BernoulliMod660799_6260.not_dvd
  · exact BernoulliMod698371_6260.not_dvd
  · exact BernoulliMod792301_6260.not_dvd
  · exact BernoulliMod854921_6260.not_dvd
  · exact BernoulliMod873707_6260.not_dvd
  · exact BernoulliMod998947_6260.not_dvd


set_option maxRecDepth 8192 in
/-- The Bernoulli certificates exclude all remaining admissible prime
cofactors below 1005209. -/
theorem not_quartic_zero_of_composite_with_6263_lt_1005209_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 1005209) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hsmall : n < 6263 * 253769
  · exact not_quartic_zero_of_composite_with_6263_lt_253769_mul n hn ho hcomp hfactor hsmall
  intro hd
  obtain ⟨q, hqlt, rfl, hqprime, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor n 1005209 hn ho hcomp hfactor hbound (by decide) hd
  have hqlb : 253769 ≤ q := by
    by_contra! h
    exact hsmall (Nat.mul_lt_mul_of_pos_left h (by decide))
  have hqmod : q % 6262 = 3289 := hqclass
  have hqeq : 3289 + 6262 * (q / 6262) = q := by
    rw [← hqmod]
    exact Nat.mod_add_div _ _
  let i : Fin 120 := ⟨q / 6262 - 40, by omega⟩
  have hi : 3289 + 6262 * (40 + i.val) = q := by
    dsimp [i]
    rw [show 40 + (q / 6262 - 40) = q / 6262 by omega, hqeq]
  have hp : (3289 + 6262 * (40 + i.val)).Prime := hi.symm ▸ hqprime
  have hm := cofactor6263BelowMillion_complete i hp
  rw [hi] at hm
  have hnum := cofactor_bernoulli_num_dvd_of_quartic_zero 6263 q
    (by decide) hqprime (by omega) (by decide) hd
  exact cofactor6263BelowMillion_not_dvd q hm hnum

end OMA.A284760

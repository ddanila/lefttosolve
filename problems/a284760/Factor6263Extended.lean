import Factor6263
-- Generate this dependency with generate_modular_sum.py 2220577129 295131346 47123 OUTPUT.
import ModularSum2220577129_295131346_47123
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 8192 in
/-- The two admissible prime cofactors below 122267 both fail the square test. -/
theorem not_quartic_zero_of_composite_with_6263_lt_122267_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 122267) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hsmall : n < 6263 * 47123
  · exact not_quartic_zero_of_composite_with_6263_lt n hn ho hcomp hfactor hsmall
  intro hd
  obtain ⟨q, hqlt, rfl, hqprime, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor n 122267 hn ho hcomp hfactor hbound (by decide) hd
  have hqlb : 47123 ≤ q := by
    by_contra! h
    exact hsmall (Nat.mul_lt_mul_of_pos_left h (by decide))
  have hqmod : q % 6262 = 3289 := hqclass
  have hqeq : 3289 + 6262 * (q / 6262) = q := by
    rw [← hqmod]
    exact Nat.mod_add_div _ _
  have candidates : ∀ i : Fin 12, (3289 + 6262 * (7 + i.val)).Prime →
      3289 + 6262 * (7 + i.val) = 47123 := by
    intro i
    fin_cases i <;> norm_num
  have hqexact : q = 47123 := by
    have h := candidates ⟨q / 6262 - 7, by omega⟩
    change (3289 + 6262 * (7 + (q / 6262 - 7))).Prime →
      3289 + 6262 * (7 + (q / 6262 - 7)) = 47123 at h
    rw [show 7 + (q / 6262 - 7) = q / 6262 by omega, hqeq] at h
    exact h hqprime
  subst q
  have hres : (∑ i ∈ range 47123, modularPower (47123 ^ 2) i (6263 * 47123 - 3)) %
      47123 ^ 2 ≠ 0 := by
    rw [show (47123 : ℕ) ^ 2 = 2220577129 by decide,
      show 6263 * 47123 - 3 = 295131346 by decide,
      ModularSum2220577129_295131346_47123.residue]
    decide
  exact not_quartic_zero_of_6263_cofactor_residue 47123 hqprime hn ho hres hd

end OMA.A284760

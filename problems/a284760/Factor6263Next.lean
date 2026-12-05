import Factor6263Extended
-- Generate this dependency with generate_modular_sum.py 14949219289 6260 122267 OUTPUT.
import ModularSum14949219289_6260_122267
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 8192 in
/-- The third admissible prime cofactor also fails the square test. -/
theorem not_quartic_zero_of_composite_with_6263_lt_159839_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 159839) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hsmall : n < 6263 * 122267
  · exact not_quartic_zero_of_composite_with_6263_lt_122267_mul n hn ho hcomp hfactor hsmall
  intro hd
  obtain ⟨q, hqlt, rfl, hqprime, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor n 159839 hn ho hcomp hfactor hbound (by decide) hd
  have hqlb : 122267 ≤ q := by
    by_contra! h
    exact hsmall (Nat.mul_lt_mul_of_pos_left h (by decide))
  have hqmod : q % 6262 = 3289 := hqclass
  have hqeq : 3289 + 6262 * (q / 6262) = q := by
    rw [← hqmod]
    exact Nat.mod_add_div _ _
  have candidates : ∀ i : Fin 6, (3289 + 6262 * (19 + i.val)).Prime →
      3289 + 6262 * (19 + i.val) = 122267 := by
    intro i
    fin_cases i <;> norm_num
  have hqexact : q = 122267 := by
    have h := candidates ⟨q / 6262 - 19, by omega⟩
    change (3289 + 6262 * (19 + (q / 6262 - 19))).Prime →
      3289 + 6262 * (19 + (q / 6262 - 19)) = 122267 at h
    rw [show 19 + (q / 6262 - 19) = q / 6262 by omega, hqeq] at h
    exact h hqprime
  subst q
  have hres : (∑ i ∈ range 122267, modularPower (122267 ^ 2) i 6260) %
      122267 ^ 2 ≠ 0 := by
    rw [show (122267 : ℕ) ^ 2 = 14949219289 by decide,
      ModularSum14949219289_6260_122267.residue]
    decide
  exact not_quartic_zero_of_6263_cofactor_reduced_residue 122267 hqprime
    (by decide) hn ho hres hd

end OMA.A284760

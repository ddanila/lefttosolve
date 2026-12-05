import Factor6263Next
-- Generate this dependency with generate_bernoulli_certificate.py 159839 6260 OUTPUT.
import BernoulliMod159839_6260
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 8192 in
/-- The fourth admissible prime cofactor fails the Bernoulli numerator test. -/
theorem not_quartic_zero_of_composite_with_6263_lt_253769_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n)
    (hbound : n < 6263 * 253769) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hsmall : n < 6263 * 159839
  · exact not_quartic_zero_of_composite_with_6263_lt_159839_mul n hn ho hcomp hfactor hsmall
  intro hd
  obtain ⟨q, hqlt, rfl, hqprime, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor n 253769 hn ho hcomp hfactor hbound (by decide) hd
  have hqlb : 159839 ≤ q := by
    by_contra! h
    exact hsmall (Nat.mul_lt_mul_of_pos_left h (by decide))
  have hqmod : q % 6262 = 3289 := hqclass
  have hqeq : 3289 + 6262 * (q / 6262) = q := by
    rw [← hqmod]
    exact Nat.mod_add_div _ _
  have candidates : ∀ i : Fin 15, (3289 + 6262 * (25 + i.val)).Prime →
      3289 + 6262 * (25 + i.val) = 159839 := by
    intro i
    fin_cases i <;> norm_num
  have hqexact : q = 159839 := by
    have h := candidates ⟨q / 6262 - 25, by omega⟩
    change (3289 + 6262 * (25 + (q / 6262 - 25))).Prime →
      3289 + 6262 * (25 + (q / 6262 - 25)) = 159839 at h
    rw [show 25 + (q / 6262 - 25) = q / 6262 by omega, hqeq] at h
    exact h hqprime
  subst q
  have hnum := cofactor_bernoulli_num_dvd_of_quartic_zero 6263 159839
    (by decide) hqprime (by decide) (by decide) hd
  exact BernoulliMod159839_6260.not_dvd hnum

end OMA.A284760

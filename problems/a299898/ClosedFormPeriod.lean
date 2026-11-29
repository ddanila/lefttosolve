import OMAStatements.S_oeis_a299898
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace A299898

open OMA.S_oeis_a299898

def quadraticPart (n : ℕ) : ℚ := (11/7 : ℚ) * (n : ℚ)^2 - (13/63 : ℚ) * n + 31/42

def periodicPart (n : ℕ) : ℚ :=
  closedForm n - quadraticPart n + (if n = 0 then 1 else 0)

theorem closedForm_parts (n : ℕ) :
    closedForm n = quadraticPart n + periodicPart n - (if n = 0 then 1 else 0) := by
  unfold periodicPart
  ring

private theorem remQ_of_modEq {a b d : ℕ} (e : a ≡ b [MOD d]) : remQ a d = remQ b d :=
  congrArg (fun n : ℕ => (n : ℚ)) e

private theorem shift_modEq (n d : ℕ) (divides : d ∣ 504) : n+504 ≡ n [MOD d] :=
  Nat.add_modEq_left_iff.mpr divides

theorem periodicPart_step (n : ℕ) : periodicPart (n+504) = periodicPart n := by
  have h4 := shift_modEq n 4 (by decide)
  have h7 := shift_modEq n 7 (by decide)
  have h8 := shift_modEq n 8 (by decide)
  have h9 := shift_modEq n 9 (by decide)
  have rearrange7 : remQ (3*(n+504)^2+3*(n+504)+1) 7 = remQ (3*n^2+3*n+1) 7 :=
    remQ_of_modEq ((((h7.pow 2).mul_left 3).add (h7.mul_left 3)).add_right 1)
  have rearrange4 : remQ ((n+504)^2+(n+504)+2) 4 = remQ (n^2+n+2) 4 :=
    remQ_of_modEq (((h4.pow 2).add h4).add_right 2)
  have rearrange9 : remQ (7*(n+504)+4) 9 = remQ (7*n+4) 9 :=
    remQ_of_modEq ((h9.mul_left 7).add_right 4)
  have seven (k : ℕ) := remQ_of_modEq (h7.add_right k)
  have eight (k : ℕ) := remQ_of_modEq (h8.add_right k)
  have nine (k : ℕ) := remQ_of_modEq (h9.add_right k)
  unfold periodicPart closedForm quadraticPart
  simp only [rearrange7, rearrange4, rearrange9, seven, eight, nine,
    remQ_of_modEq h7, remQ_of_modEq h8, remQ_of_modEq h9]
  ring

theorem periodicPart_add_periods (n k : ℕ) : periodicPart (n+504*k) = periodicPart n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, periodicPart_step, ih]

theorem periodicPart_reduce (n : ℕ) : periodicPart n = periodicPart (n%504) := by
  conv_lhs => rw [← Nat.mod_add_div n 504]
  exact periodicPart_add_periods _ _

#print axioms periodicPart_reduce

end A299898

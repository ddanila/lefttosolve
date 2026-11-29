import OMAStatements.S_oeis_a125054
import Binomial
import Fraction
import Trigonometric

namespace A125054

open OMA.S_oeis_a125054

theorem statement_entringer (n k : Nat) :
    OMA.S_oeis_a125054.entringer n k = A125054.entringer n k := by
  induction n generalizing k with
  | zero => simp [OMA.S_oeis_a125054.entringer, A125054.entringer]
  | succ n ih =>
    induction k with
    | zero => simp [OMA.S_oeis_a125054.entringer, A125054.entringer]
    | succ k hk => simp [OMA.S_oeis_a125054.entringer, A125054.entringer, ih, hk]

theorem statement_denominator (d j : Nat) : T d j = denominator d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => simp [T, denominator, c, fractionWeight, ih]

theorem statement_series (d : Nat) : G d = conjecturedSeries d := by
  rw [G, statement_denominator, conjecturedSeries]

theorem statement_sequence (n : Nat) : a n = moment original n := by
  rw [a, original_binomial_derivative]
  simp only [tangent, statement_entringer, endpoint_eq_derivative_moment]

end A125054

theorem OMA.solution : type_of% @OMA.S_oeis_a125054.main := by
  intro n
  obtain ⟨N, h⟩ := A125054.eventually_coeff_conjecturedSeries n
  refine ⟨N, fun d hd => ?_⟩
  rw [A125054.statement_series, A125054.statement_sequence]
  exact h d hd

#print axioms OMA.solution

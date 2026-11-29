import OrdinaryRecurrence
import Mathlib.Tactic.IntervalCases

namespace A387171

open OMA.S_oeis_a387171 PowerSeries

def recurrenceRhs (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  -f (n-1) + f (n-2) + 3*f (n-3) + 3*f (n-4) - f (n-5) -
    4*f (n-6) - 4*f (n-7) - f (n-8) + 3*f (n-9) + 3*f (n-10) +
      f (n-11) - f (n-12) - f (n-13)

private theorem closedForm_shift (r t : ℕ) :
    closedForm (r+12*t) =
      let z : ℚ := (r : ℚ)+12*t
      (-5 : ℚ) + 1421*z/144 - 35*z^2/6 + 139*z^3/144 -
        (((r/4 : ℕ) : ℚ)+3*t)/4 +
        (-1+2*z/3)*(((r/3 : ℕ) : ℚ)+4*t) +
        (-27/8+29*z/8-3*z^2/4)*(((r/2 : ℕ) : ℚ)+6*t) -
        ((((r+1)/4 : ℕ) : ℚ)+3*t)/4 +
        (-2/3+z/3)*((((r+1)/3 : ℕ) : ℚ)+4*t) := by
  unfold closedForm
  rw [show (r+12*t)/4 = r/4+3*t by omega,
    show (r+12*t)/3 = r/3+4*t by omega,
    show (r+12*t)/2 = r/2+6*t by omega,
    show (r+12*t+1)/4 = (r+1)/4+3*t by omega,
    show (r+12*t+1)/3 = (r+1)/3+4*t by omega]
  push_cast
  rfl

set_option maxHeartbeats 0 in
theorem closedForm_recurrence (n : ℕ) (hn : 14 ≤ n) :
    closedForm n = recurrenceRhs closedForm n := by
  let r := (n-14)%12
  let t := (n-14)/12
  have low : r < 12 := by dsimp [r]; omega
  have form : n = 14+r+12*t := by dsimp [r,t]; omega
  rw [form, recurrenceRhs]
  have move (j : ℕ) (hj : j ≤ 13) : 14+r+12*t-j = (14+r-j)+12*t := by omega
  rw [move 1 (by decide), move 2 (by decide), move 3 (by decide), move 4 (by decide),
    move 5 (by decide), move 6 (by decide), move 7 (by decide), move 8 (by decide),
    move 9 (by decide), move 10 (by decide), move 11 (by decide), move 12 (by decide),
    move 13 (by decide)]
  simp only [closedForm_shift]
  clear_value r t
  interval_cases r <;> norm_num <;> ring

private theorem gapCount3_eval (n : ℕ) :
    ((gaps3 n).card : ℚ) = if 6 ≤ n then (weightCount [3,2,1] (n-6) : ℚ) else 0 := by
  rw [← coeff_gaps3, coeff_X_pow_mul']
  split
  · rw [coeff_geometricProduct]
  · rfl

private theorem gapCount4_eval (n : ℕ) :
    ((gaps4 n).card : ℚ) = if 10 ≤ n then (weightCount [4,3,2,1] (n-10) : ℚ) else 0 := by
  rw [← coeff_gaps4, coeff_X_pow_mul']
  split
  · rw [coeff_geometricProduct]
  · rfl

private theorem a_eval (n : ℕ) :
    (a n : ℚ) =
      (if 10 ≤ n then (weightCount [4,3,2,1] (n-10) : ℚ) else 0) +
      ((n-1 : ℕ) : ℚ)*(if 6 ≤ n then (weightCount [3,2,1] (n-6) : ℚ) else 0) +
      (splitContribution n : ℚ) := by
  rw [a_eq_family_counts, card_stripFamily, card_distinctParts4, card_parallelFamily,
    card_distinctParts3]
  unfold splitContribution
  push_cast
  rw [gapCount3_eval, gapCount4_eval]
  ring

private theorem a_initial (n : ℕ) (pos : 1 ≤ n) (small : n < 14) :
    (a n : ℚ) = closedForm n := by
  have c1 : (splitContribution 1 : ℚ) = 0 := by
    calc
      _ = 4*(0 : ℚ)^3-9/2*(0 : ℚ)^2+(0 : ℚ)/2 := splitContribution_odd 0
      _ = _ := by norm_num
  have c2 : (splitContribution 2 : ℚ) = 0 := by
    calc
      _ = 4*(0 : ℚ)^3-0 := splitContribution_even 0
      _ = _ := by norm_num
  have c3 : (splitContribution 3 : ℚ) = 0 := by
    calc
      _ = 4*(1 : ℚ)^3-9/2*(1 : ℚ)^2+(1 : ℚ)/2 := splitContribution_odd 1
      _ = _ := by norm_num
  have c4 : (splitContribution 4 : ℚ) = 3 := by
    calc
      _ = 4*(1 : ℚ)^3-1 := splitContribution_even 1
      _ = _ := by norm_num
  have c5 : (splitContribution 5 : ℚ) = 15 := by
    calc
      _ = 4*(2 : ℚ)^3-9/2*(2 : ℚ)^2+(2 : ℚ)/2 := splitContribution_odd 2
      _ = _ := by norm_num
  have c6 : (splitContribution 6 : ℚ) = 30 := by
    calc
      _ = 4*(2 : ℚ)^3-2 := splitContribution_even 2
      _ = _ := by norm_num
  have c7 : (splitContribution 7 : ℚ) = 69 := by
    calc
      _ = 4*(3 : ℚ)^3-9/2*(3 : ℚ)^2+(3 : ℚ)/2 := splitContribution_odd 3
      _ = _ := by norm_num
  have c8 : (splitContribution 8 : ℚ) = 105 := by
    calc
      _ = 4*(3 : ℚ)^3-3 := splitContribution_even 3
      _ = _ := by norm_num
  have c9 : (splitContribution 9 : ℚ) = 186 := by
    calc
      _ = 4*(4 : ℚ)^3-9/2*(4 : ℚ)^2+(4 : ℚ)/2 := splitContribution_odd 4
      _ = _ := by norm_num
  have c10 : (splitContribution 10 : ℚ) = 252 := by
    calc
      _ = 4*(4 : ℚ)^3-4 := splitContribution_even 4
      _ = _ := by norm_num
  have c11 : (splitContribution 11 : ℚ) = 390 := by
    calc
      _ = 4*(5 : ℚ)^3-9/2*(5 : ℚ)^2+(5 : ℚ)/2 := splitContribution_odd 5
      _ = _ := by norm_num
  have c12 : (splitContribution 12 : ℚ) = 495 := by
    calc
      _ = 4*(5 : ℚ)^3-5 := splitContribution_even 5
      _ = _ := by norm_num
  have c13 : (splitContribution 13 : ℚ) = 705 := by
    calc
      _ = 4*(6 : ℚ)^3-9/2*(6 : ℚ)^2+(6 : ℚ)/2 := splitContribution_odd 6
      _ = _ := by norm_num
  interval_cases n <;> simp only [a_eval, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] <;> decide +kernel

theorem floor_formula (n : ℕ) (positive : 1 ≤ n) : (a n : ℚ) = closedForm n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 14
    · exact a_initial n positive small
    have large : 14 ≤ n := by omega
    have earlier (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 13) :
        (a (n-j) : ℚ) = closedForm (n-j) :=
      ih _ (by omega) (by omega)
    have recurrence : (a n : ℚ) = recurrenceRhs (fun k => (a k : ℚ)) n := by
      unfold recurrenceRhs
      have lifted := congrArg (fun x : ℤ => (x : ℚ)) (ordinary_recurrence n large)
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
        Int.cast_ofNat] using lifted
    rw [recurrence, closedForm_recurrence n large, recurrenceRhs, recurrenceRhs]
    simp only [earlier 1 (by decide) (by decide), earlier 2 (by decide) (by decide),
      earlier 3 (by decide) (by decide), earlier 4 (by decide) (by decide),
      earlier 5 (by decide) (by decide), earlier 6 (by decide) (by decide),
      earlier 7 (by decide) (by decide), earlier 8 (by decide) (by decide),
      earlier 9 (by decide) (by decide), earlier 10 (by decide) (by decide),
      earlier 11 (by decide) (by decide), earlier 12 (by decide) (by decide),
      earlier 13 (by decide) (by decide)]

private theorem floor_sparse (n : ℕ) (positive : 1 ≤ n) :
    closedForm (6*n+3) =
      closedForm (6*n-3)-3*closedForm (6*n-1)+3*closedForm (6*n+1)+30 := by
  obtain ⟨t, odd | even⟩ : ∃ t : ℕ, n = 2*t+1 ∨ n = 2*t+2 := by
    refine ⟨(n-1)/2, ?_⟩
    omega
  · rw [odd, show 6*(2*t+1)+3 = 9+12*t by omega,
      show 6*(2*t+1)-3 = 3+12*t by omega,
      show 6*(2*t+1)-1 = 5+12*t by omega,
      show 6*(2*t+1)+1 = 7+12*t by omega]
    simp only [closedForm_shift]
    norm_num
    ring
  · rw [even, show 6*(2*t+2)+3 = 15+12*t by omega,
      show 6*(2*t+2)-3 = 9+12*t by omega,
      show 6*(2*t+2)-1 = 11+12*t by omega,
      show 6*(2*t+2)+1 = 13+12*t by omega]
    simp only [closedForm_shift]
    norm_num
    ring

theorem sparse_recurrence (n : ℕ) (positive : 1 ≤ n) :
    (a (6*n+3) : ℤ) =
      (a (6*n-3) : ℤ) - 3*(a (6*n-1) : ℤ) + 3*(a (6*n+1) : ℤ) + 30 := by
  have h := floor_sparse n positive
  rw [← floor_formula _ (by omega : 1 ≤ 6*n+3),
    ← floor_formula _ (by omega : 1 ≤ 6*n-3),
    ← floor_formula _ (by omega : 1 ≤ 6*n-1),
    ← floor_formula _ (by omega : 1 ≤ 6*n+1)] at h
  exact_mod_cast h

#print axioms floor_formula
#print axioms sparse_recurrence

end A387171

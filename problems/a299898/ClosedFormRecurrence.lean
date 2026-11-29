import ClosedFormSeries
import Mathlib.Algebra.Polynomial.Roots

namespace A299898

open OMA.S_oeis_a299898 Polynomial Finset

def recurrenceWeight {R : Type*} [Ring R] (k : ℕ) (x : R) : R :=
  let (c3, c2, c1) := recurrenceCoefficients[k]?.getD (0, 0, 0)
  c3*x^3 + c2*x^2 + c1*x

def closedRecurrence (n : ℕ) : ℚ :=
  ∑ k ∈ range recurrenceCoefficients.length, recurrenceWeight k (n : ℚ) * closedForm (n+k)

noncomputable def progression (r : ℕ) : ℚ[X] := C (r : ℚ) + C 504 * X

noncomputable def progressionForm (r : ℕ) : ℚ[X] :=
  C (11/7) * progression r ^ 2 - C (13/63) * progression r + C (31/42 + periodicPart r)

noncomputable def progressionRecurrence (r : ℕ) : ℚ[X] :=
  ∑ k ∈ range recurrenceCoefficients.length,
    recurrenceWeight k (progression r) * progressionForm (r+k)

theorem progression_degree (r : ℕ) : (progression r).natDegree ≤ 1 := by
  unfold progression
  exact (natDegree_add_le _ _).trans (by simp)

theorem progressionForm_degree (r : ℕ) : (progressionForm r).natDegree ≤ 2 := by
  have d := progression_degree r
  have square : ((progression r)^2).natDegree ≤ 2 :=
    natDegree_pow_le.trans (by omega)
  unfold progressionForm
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simpa using square)
    · exact natDegree_mul_le.trans (by simpa using d.trans (show 1 ≤ 2 by decide))
  · simp

theorem recurrenceWeight_degree (k r : ℕ) : (recurrenceWeight k (progression r)).natDegree ≤ 3 := by
  have d := progression_degree r
  unfold recurrenceWeight
  split
  rename_i a b c _
  have bound (m : ℕ) (hm : m ≤ 3) : ((progression r)^m).natDegree ≤ 3 :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ d).trans (by simpa))
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simpa using bound 3 (by decide))
    · exact natDegree_mul_le.trans (by simpa using bound 2 (by decide))
  · exact natDegree_mul_le.trans (by simpa using d.trans (show 1 ≤ 3 by decide))

theorem progressionRecurrence_degree (r : ℕ) : (progressionRecurrence r).natDegree ≤ 5 := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact natDegree_mul_le_of_le (recurrenceWeight_degree k r) (progressionForm_degree (r+k))

theorem eval_progression (r t : ℕ) : (progression r).eval (t : ℚ) = ((r+504*t : ℕ) : ℚ) := by
  simp [progression]

theorem eval_progressionForm (r t : ℕ) (pos : 0 < r) :
    (progressionForm r).eval (t : ℚ) = closedForm (r+504*t) := by
  rw [closedForm_parts, periodicPart_add_periods, if_neg (by omega : r+504*t ≠ 0)]
  simp [progressionForm, eval_progression, quadraticPart]
  ring

theorem eval_progressionRecurrence (r t : ℕ) (pos : 0 < r) :
    (progressionRecurrence r).eval (t : ℚ) = closedRecurrence (r+504*t) := by
  unfold progressionRecurrence closedRecurrence
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_progressionForm _ _ (by omega), show r+k+504*t = r+504*t+k by omega]
  congr 1
  unfold recurrenceWeight
  split
  simp [eval_progression]

theorem recurrence_of_closedRecurrence (closed : ∀ n, (a n : ℚ) = closedForm n)
    (zero : ∀ n, closedRecurrence n = 0) (n : ℕ) : recurrenceSum n = 0 := by
  have eq : (recurrenceSum n : ℚ) = closedRecurrence n := by
    unfold recurrenceSum closedRecurrence
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro k _
    unfold recurrenceWeight
    split
    simp_all [Int.cast_natCast]
  exact Int.cast_eq_zero.mp (eq.trans (zero n))

def scaledRemainder (n modulus : ℕ) : ℤ := (n % modulus : ℕ)

def scaledForm (n : ℕ) : ℤ :=
  let r7 := scaledRemainder (3*n^2+3*n+1) 7 + scaledRemainder n 7 + scaledRemainder (n+1) 7
    - scaledRemainder (n+2) 7 - scaledRemainder (n+4) 7
  let r8 := 4 * scaledRemainder (n+5) 8 + 3 * scaledRemainder (n+4) 8
    - 4 * scaledRemainder (n+7) 8 - 3 * scaledRemainder n 8
  let r9 := scaledRemainder (7*n+4) 9 + 2 * scaledRemainder n 9 + scaledRemainder (n+1) 9
    + scaledRemainder (n+2) 9 - scaledRemainder (n+3) 9 - 2 * scaledRemainder (n+4) 9
    - 2 * scaledRemainder (n+5) 9 + scaledRemainder (n+8) 9
  792 * (n : ℤ)^2 - 104*n + 372 + 72*r7 + 504*scaledRemainder (n^2+n+2) 4
    + 63*r8 + 56*r9 - (if n = 0 then 504 else 0)

theorem scaledForm_cast (n : ℕ) : (scaledForm n : ℚ) = 504 * closedForm n := by
  unfold scaledForm scaledRemainder closedForm remQ
  split <;> simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_zero] <;> ring

def scaledRecurrence (n : ℕ) : ℤ :=
  ∑ k ∈ range recurrenceCoefficients.length, recurrenceWeight k (n : ℤ) * scaledForm (n+k)

theorem scaledRecurrence_cast (n : ℕ) :
    (scaledRecurrence n : ℚ) = 504 * closedRecurrence n := by
  unfold scaledRecurrence closedRecurrence
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul, scaledForm_cast]
  unfold recurrenceWeight
  split
  push_cast
  ring

theorem closedRecurrence_of_scaled_zero (n : ℕ) (h : scaledRecurrence n = 0) :
    closedRecurrence n = 0 := by
  have eq := scaledRecurrence_cast n
  rw [h, Int.cast_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by decide)

def checkRecurrenceRow (row : ℕ) : Bool :=
  (List.range 12).all fun offset =>
    (List.range 6).all fun t => decide (scaledRecurrence (12*row+offset+1+504*t) = 0)

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem recurrenceRow0 : checkRecurrenceRow 0 = true := by decide +kernel
private theorem recurrenceRow1 : checkRecurrenceRow 1 = true := by decide +kernel
private theorem recurrenceRow2 : checkRecurrenceRow 2 = true := by decide +kernel
private theorem recurrenceRow3 : checkRecurrenceRow 3 = true := by decide +kernel
private theorem recurrenceRow4 : checkRecurrenceRow 4 = true := by decide +kernel
private theorem recurrenceRow5 : checkRecurrenceRow 5 = true := by decide +kernel
private theorem recurrenceRow6 : checkRecurrenceRow 6 = true := by decide +kernel
private theorem recurrenceRow7 : checkRecurrenceRow 7 = true := by decide +kernel
private theorem recurrenceRow8 : checkRecurrenceRow 8 = true := by decide +kernel
private theorem recurrenceRow9 : checkRecurrenceRow 9 = true := by decide +kernel
private theorem recurrenceRow10 : checkRecurrenceRow 10 = true := by decide +kernel
private theorem recurrenceRow11 : checkRecurrenceRow 11 = true := by decide +kernel
private theorem recurrenceRow12 : checkRecurrenceRow 12 = true := by decide +kernel
private theorem recurrenceRow13 : checkRecurrenceRow 13 = true := by decide +kernel
private theorem recurrenceRow14 : checkRecurrenceRow 14 = true := by decide +kernel
private theorem recurrenceRow15 : checkRecurrenceRow 15 = true := by decide +kernel
private theorem recurrenceRow16 : checkRecurrenceRow 16 = true := by decide +kernel
private theorem recurrenceRow17 : checkRecurrenceRow 17 = true := by decide +kernel
private theorem recurrenceRow18 : checkRecurrenceRow 18 = true := by decide +kernel
private theorem recurrenceRow19 : checkRecurrenceRow 19 = true := by decide +kernel
private theorem recurrenceRow20 : checkRecurrenceRow 20 = true := by decide +kernel
private theorem recurrenceRow21 : checkRecurrenceRow 21 = true := by decide +kernel
private theorem recurrenceRow22 : checkRecurrenceRow 22 = true := by decide +kernel
private theorem recurrenceRow23 : checkRecurrenceRow 23 = true := by decide +kernel
private theorem recurrenceRow24 : checkRecurrenceRow 24 = true := by decide +kernel
private theorem recurrenceRow25 : checkRecurrenceRow 25 = true := by decide +kernel
private theorem recurrenceRow26 : checkRecurrenceRow 26 = true := by decide +kernel
private theorem recurrenceRow27 : checkRecurrenceRow 27 = true := by decide +kernel
private theorem recurrenceRow28 : checkRecurrenceRow 28 = true := by decide +kernel
private theorem recurrenceRow29 : checkRecurrenceRow 29 = true := by decide +kernel
private theorem recurrenceRow30 : checkRecurrenceRow 30 = true := by decide +kernel
private theorem recurrenceRow31 : checkRecurrenceRow 31 = true := by decide +kernel
private theorem recurrenceRow32 : checkRecurrenceRow 32 = true := by decide +kernel
private theorem recurrenceRow33 : checkRecurrenceRow 33 = true := by decide +kernel
private theorem recurrenceRow34 : checkRecurrenceRow 34 = true := by decide +kernel
private theorem recurrenceRow35 : checkRecurrenceRow 35 = true := by decide +kernel
private theorem recurrenceRow36 : checkRecurrenceRow 36 = true := by decide +kernel
private theorem recurrenceRow37 : checkRecurrenceRow 37 = true := by decide +kernel
private theorem recurrenceRow38 : checkRecurrenceRow 38 = true := by decide +kernel
private theorem recurrenceRow39 : checkRecurrenceRow 39 = true := by decide +kernel
private theorem recurrenceRow40 : checkRecurrenceRow 40 = true := by decide +kernel
private theorem recurrenceRow41 : checkRecurrenceRow 41 = true := by decide +kernel

theorem closedRecurrence_samples (r t : ℕ) (pos : 0 < r) (bound : r ≤ 504) (sample : t < 6) :
    closedRecurrence (r+504*t) = 0 := by
  have checked (row : ℕ) (small : row < 42) : checkRecurrenceRow row = true := by
    interval_cases row
    · exact recurrenceRow0
    · exact recurrenceRow1
    · exact recurrenceRow2
    · exact recurrenceRow3
    · exact recurrenceRow4
    · exact recurrenceRow5
    · exact recurrenceRow6
    · exact recurrenceRow7
    · exact recurrenceRow8
    · exact recurrenceRow9
    · exact recurrenceRow10
    · exact recurrenceRow11
    · exact recurrenceRow12
    · exact recurrenceRow13
    · exact recurrenceRow14
    · exact recurrenceRow15
    · exact recurrenceRow16
    · exact recurrenceRow17
    · exact recurrenceRow18
    · exact recurrenceRow19
    · exact recurrenceRow20
    · exact recurrenceRow21
    · exact recurrenceRow22
    · exact recurrenceRow23
    · exact recurrenceRow24
    · exact recurrenceRow25
    · exact recurrenceRow26
    · exact recurrenceRow27
    · exact recurrenceRow28
    · exact recurrenceRow29
    · exact recurrenceRow30
    · exact recurrenceRow31
    · exact recurrenceRow32
    · exact recurrenceRow33
    · exact recurrenceRow34
    · exact recurrenceRow35
    · exact recurrenceRow36
    · exact recurrenceRow37
    · exact recurrenceRow38
    · exact recurrenceRow39
    · exact recurrenceRow40
    · exact recurrenceRow41

  let row := (r-1)/12
  let offset := (r-1)%12
  have rowBound : row < 42 := by dsimp [row]; omega
  have offsetBound : offset ∈ List.range 12 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have tBound : t ∈ List.range 6 := List.mem_range.mpr sample
  have each := List.all_eq_true.mp (checked row rowBound) offset offsetBound
  have eq := of_decide_eq_true (List.all_eq_true.mp each t tBound)
  apply closedRecurrence_of_scaled_zero
  rwa [show 12*row+offset+1 = r by dsimp [row, offset]; omega] at eq

end

theorem closedRecurrence_zero (n : ℕ) : closedRecurrence n = 0 := by
  by_cases atZero : n = 0
  · subst n
    unfold closedRecurrence
    apply sum_eq_zero
    intro k _
    unfold recurrenceWeight
    split
    simp
  let r := (n-1)%504+1
  let t := (n-1)/504
  have pos : 0 < r := by dsimp [r]; omega
  have bound : r ≤ 504 := by dsimp [r]; omega
  have form : n = r+504*t := by dsimp [r, t]; omega
  have polyZero : progressionRecurrence r = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin 6 => (i.val : ℚ))
    · intro i j eq
      exact Fin.ext (Nat.cast_injective eq)
    · intro i
      rw [eval_progressionRecurrence _ _ pos]
      exact closedRecurrence_samples r i pos bound i.isLt
    · simpa using (progressionRecurrence_degree r).trans_lt (show 5 < 6 by decide)
  rw [form, ← eval_progressionRecurrence _ _ pos, polyZero, eval_zero]

theorem recurrence_of_rational (rational : denominator * generatingFunction = numerator)
    (n : ℕ) : recurrenceSum n = 0 :=
  recurrence_of_closedRecurrence (closed_form_of_rational rational) closedRecurrence_zero n

#print axioms recurrence_of_rational

end A299898

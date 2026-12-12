import MovingFrame
import OMAReductions.R_oeis_a279142_R1

namespace A279142
open OMA.S_oeis_a279142

open private cell137_neg_snd cell137_eq_model from OMAReductions.R_oeis_a279142_R1

private theorem normalized_reflect (t : ℕ) (x y : ℤ) :
    normalizedCell t x (-y) = normalizedCell t x y := by
  unfold normalizedCell
  rw [cell137_neg_snd]

/-- Reflection along the axis makes the two transverse inputs equal. -/
def axisUpdate (p c e w lateral : Bool) : Bool :=
  if p then
    if c then e && w && lateral else e ^^ w
  else
    if c then !(e ^^ w) else e || w || lateral

/-- Only these on-axis input patterns can make the next axis value
depend on the transverse row. -/
def axisSensitive (p c e w : Bool) : Bool :=
  if p then c && e && w else !c && !e && !w

private theorem axis_transition (p c e w lateral : Bool) :
    transition (if p then 580 else 886) c e w lateral lateral =
      axisUpdate p c e w lateral := by
  cases p <;> cases c <;> cases e <;> cases w <;> cases lateral <;> decide

theorem axisUpdate_eq_iff (p c e w a b : Bool) :
    axisUpdate p c e w a = axisUpdate p c e w b ↔
      (axisSensitive p c e w = true → a = b) := by
  cases p <;> cases c <;> cases e <;> cases w <;> cases a <;> cases b <;> decide

theorem movingCell_axis_succ (t d : ℕ) :
    movingCell (t + 1) (d + 2) 0 =
      axisUpdate (phase t) (movingCell t (d + 1) 0) (movingCell t d 0)
        (movingCell t (d + 2) 0) (movingCell t (d + 1) 1) := by
  rw [movingCell_succ]
  have h : movingCell t (d + 1) (0 - 1) = movingCell t (d + 1) 1 := by
    simpa [movingCell] using normalized_reflect t ((t : ℤ) - (d + 1 : ℕ)) 1
  rw [h, zero_add, axis_transition]

/-- If the previous axis cells agree, the next pair agrees exactly when
the transverse inputs agree on the sensitive patterns. -/
theorem next_axis_shift_iff (t d : ℕ)
    (hc : movingCell (t + 8) (d + 1) 0 = movingCell t (d + 1) 0)
    (he : movingCell (t + 8) d 0 = movingCell t d 0)
    (hw : movingCell (t + 8) (d + 2) 0 = movingCell t (d + 2) 0) :
    movingCell (t + 1 + 8) (d + 2) 0 = movingCell (t + 1) (d + 2) 0 ↔
      (axisSensitive (phase t) (movingCell t (d + 1) 0) (movingCell t d 0)
        (movingCell t (d + 2) 0) = true →
          movingCell (t + 8) (d + 1) 1 = movingCell t (d + 1) 1) := by
  have hp : phase (t + 8) = phase t := by unfold phase; rw [show (t + 8) % 2 = t % 2 by omega]
  rw [show t + 1 + 8 = (t + 8) + 1 by omega, movingCell_axis_succ (t + 8) d,
    movingCell_axis_succ t d, hp, hc, he, hw, axisUpdate_eq_iff]


private theorem initial_axis_shift (d : ℕ) (hd : d < 4) :
    movingCell (4 + 8) d 0 = movingCell 4 d 0 := by
  unfold movingCell normalizedCell
  have h12 : cell 137 12 ((12 : ℤ) - d) 0 =
      cell 137 4 ((4 : ℤ) - d) 0 := by
    rw [cell137_eq_model 12 (by decide), cell137_eq_model 4 (by decide)]
    interval_cases d <;> decide
  change (cell 137 12 ((12 : ℤ) - d) 0 ^^ phase 12) =
    (cell 137 4 ((4 : ℤ) - d) 0 ^^ phase 4)
  rw [h12, show phase 12 = phase 4 by decide]

/-- At each step the only new on-axis cell is at x = 1. In the
interior the induction needs equality on the adjacent row only on the
two sensitive input patterns. -/
theorem axisShift_from_local
    (entry : ∀ t ≥ 4, movingCell (t + 1 + 8) t 0 = movingCell (t + 1) t 0)
    (lateral : ∀ t ≥ 4, ∀ d : ℕ, d + 2 < t →
      axisSensitive (phase t) (movingCell t (d + 1) 0) (movingCell t d 0)
        (movingCell t (d + 2) 0) = true →
          movingCell (t + 8) (d + 1) 1 = movingCell t (d + 1) 1) :
    OMA.R_oeis_a279142_R1.H1 := by
  have frame : ∀ t ≥ 4, ∀ d < t, movingCell (t + 8) d 0 = movingCell t d 0 := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro ht e he
      by_cases h4 : 4 ≤ t
      · by_cases hentry : e = t
        · subst e
          exact entry t h4
        · have hel : e < t := by omega
          rcases e with _ | _ | d
          · simp only [movingCell_zero]
          · rw [movingCell_axis_one, movingCell_axis_one]
            unfold phase
            rw [show (t + 1 + 8) % 2 = (t + 1) % 2 by omega]
          · exact (next_axis_shift_iff t d (ih h4 _ (by omega))
              (ih h4 _ (by omega)) (ih h4 _ hel)).mpr (lateral t h4 d hel)
      · have ht4 : t + 1 = 4 := by omega
        rw [ht4]
        exact initial_axis_shift e (by omega)
  intro t x ht hx hxt
  let d := t - x
  have h := frame t ht d (by dsimp [d]; omega)
  unfold movingCell at h
  have hx0 : (t : ℤ) - (d : ℤ) = (x : ℤ) := by dsimp [d]; omega
  have hx8 : ((t + 8 : ℕ) : ℤ) - (d : ℤ) = ((x + 8 : ℕ) : ℤ) := by
    dsimp [d]
    omega
  rw [hx0, hx8] at h
  exact (normalizedCell_eq_iff t 8 _ _ _ _ (by decide)).mp h

#print axioms axisShift_from_local
#print axioms next_axis_shift_iff

end A279142

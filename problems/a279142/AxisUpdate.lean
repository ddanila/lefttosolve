import MovingFrame
import OMAReductions.R_oeis_a279142_R1

namespace A279142

open private cell137_neg_snd from OMAReductions.R_oeis_a279142_R1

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

#print axioms next_axis_shift_iff

end A279142

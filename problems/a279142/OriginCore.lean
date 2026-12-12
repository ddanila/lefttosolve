import MovingFrame
import OMAReductions.R_oeis_a279142_R1

namespace A279142

open private cell137_neg_fst cell137_neg_snd cell137_comm cell137_eq_model from
  OMAReductions.R_oeis_a279142_R1

private theorem reflectX (t : ℕ) (x y : ℤ) :
    normalizedCell t (-x) y = normalizedCell t x y := by
  unfold normalizedCell
  rw [cell137_neg_fst]

private theorem reflectY (t : ℕ) (x y : ℤ) :
    normalizedCell t x (-y) = normalizedCell t x y := by
  unfold normalizedCell
  rw [cell137_neg_snd]

private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    normalizedCell t y x = normalizedCell t x y := by
  unfold normalizedCell
  rw [cell137_comm]

/-- The three near-origin states that can be propagated together. -/
def originCore (t : ℕ) : Prop :=
  normalizedCell t 0 0 = true ∧ normalizedCell t 1 0 = phase t ∧
    normalizedCell t 1 1 = false

private theorem originCore_four : originCore 4 := by
  unfold originCore normalizedCell
  rw [cell137_eq_model 4 (by decide), cell137_eq_model 4 (by decide),
    cell137_eq_model 4 (by decide)]
  decide

/-- At odd phases the two diagonal inputs cancel by symmetry. At even
phases the only extra condition is that cell (2,1) is off. -/
theorem originCore_step (t : ℕ) (h : originCore t) :
    originCore (t + 1) ↔ (phase t = false → normalizedCell t 2 1 = false) := by
  obtain ⟨h0, h1, hdiag⟩ := h
  have hx : normalizedCell t (-1) 0 = phase t := (reflectX t 1 0).trans h1
  have hy : normalizedCell t 0 1 = phase t := (swapCoordinates t 1 0).trans h1
  have hy' : normalizedCell t 0 (-1) = phase t := (reflectY t 0 1).trans hy
  have hd' : normalizedCell t 1 (-1) = false := (reflectY t 1 1).trans hdiag
  have hswap : normalizedCell t 1 2 = normalizedCell t 2 1 := swapCoordinates t 2 1
  unfold originCore
  rw [normalizedCell_succ t 0 0, normalizedCell_succ t 1 0, normalizedCell_succ t 1 1,
    phase_succ]
  norm_num only [zero_add, sub_zero, show (0 : ℤ) - 1 = -1 by decide,
    show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) + 1 = 2 by decide,
    h0, h1, hdiag, hx, hy, hy', hd', hswap]
  cases phase t <;> cases normalizedCell t 2 0 <;> cases normalizedCell t 2 1 <;> decide

/-- The one even-phase guard suffices for the three exact core states. -/
theorem originCore_from_guard
    (guard : ∀ t ≥ 4, phase t = false → normalizedCell t 2 1 = false) :
    ∀ t ≥ 4, originCore t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact originCore_four
  | succ t ht ih => exact (originCore_step t ih).mpr (guard t ht)

/-- The entry at x = 1 is covered by the core guard together with
vanishing of the original cell at x = 9 from generation 13. -/
theorem axis_entry_from_guard
    (guard : ∀ t ≥ 4, phase t = false → normalizedCell t 2 1 = false)
    (far : ∀ t ≥ 13, OMA.S_oeis_a279142.cell 137 t 9 0 = false) :
    ∀ t ≥ 4, movingCell (t + 1 + 8) t 0 = movingCell (t + 1) t 0 := by
  intro t ht
  have h1 := (originCore_from_guard guard (t + 1) (by omega)).2.1
  unfold movingCell
  have hx1 : (((t + 1 : ℕ) : ℤ) - t) = 1 := by push_cast; ring
  have hx9 : (((t + 1 + 8 : ℕ) : ℤ) - t) = 9 := by push_cast; ring
  rw [hx1, hx9, h1]
  unfold normalizedCell
  rw [far _ (by omega)]
  simp only [Bool.false_xor]
  unfold phase
  rw [show (t + 1 + 8) % 2 = (t + 1) % 2 by omega]

#print axioms axis_entry_from_guard
#print axioms originCore_from_guard

end A279142

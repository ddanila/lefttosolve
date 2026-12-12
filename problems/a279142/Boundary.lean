import Normalized
import Mathlib.Data.Nat.Choose.Lucas

namespace A279142

/-- The diagonal of coordinate sum t at generation t. -/
def diagonalCell (t : ℕ) (y : ℤ) : Bool := normalizedCell t ((t : ℤ) - y) y

private theorem outside_sum (t : ℕ) (x y : ℤ) (h : (t : ℤ) < x + y) :
    normalizedCell t x y = false := by
  apply normalizedCell_outside
  have hx : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
  have hy : y ≤ (y.natAbs : ℤ) := Int.le_natAbs
  omega

private theorem diagonal_rule (p a b : Bool) :
    transition (if p then 580 else 886) false false a false b =
      (if p then a ^^ b else a || b) := by
  cases p <;> cases a <;> cases b <;> decide

/-- Only the two inward neighbors can affect the advancing diagonal. -/
theorem diagonalCell_succ (t : ℕ) (y : ℤ) :
    diagonalCell (t + 1) y =
      if phase t then diagonalCell t y ^^ diagonalCell t (y - 1)
      else diagonalCell t y || diagonalCell t (y - 1) := by
  unfold diagonalCell
  rw [normalizedCell_succ, Int.natCast_succ]
  let x := (t : ℤ) + 1 - y
  change transition (if phase t then 580 else 886) (normalizedCell t x y)
      (normalizedCell t (x + 1) y) (normalizedCell t (x - 1) y)
      (normalizedCell t x (y + 1)) (normalizedCell t x (y - 1)) = _
  have hx : (t : ℤ) < x + y := by dsimp [x]; omega
  rw [outside_sum t x y hx, outside_sum t (x + 1) y (by omega),
    outside_sum t x (y + 1) (by omega), diagonal_rule]
  dsimp [x]
  ring_nf

private theorem diagonal_negative (t : ℕ) {y : ℤ} (hy : y < 0) :
    diagonalCell t y = false := by
  apply normalizedCell_outside
  have hx : (t : ℤ) - y ≤ (((t : ℤ) - y).natAbs : ℤ) := Int.le_natAbs
  omega

private theorem pair_step (k : ℕ) (y : ℤ) :
    diagonalCell (2 * (k + 1)) y =
      ((diagonalCell (2 * k) y || diagonalCell (2 * k) (y - 1)) ^^
        (diagonalCell (2 * k) (y - 1) || diagonalCell (2 * k) (y - 2))) := by
  have hp0 : phase (2 * k) = false := by unfold phase; simp
  have hp1 : phase (2 * k + 1) = true := by
    unfold phase
    simp [show (2 * k + 1) % 2 = 1 by omega]
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    diagonalCell_succ, hp1, if_pos rfl, diagonalCell_succ, diagonalCell_succ, hp0]
  simp [show y - 1 - 1 = y - 2 by omega]

/-- At even times the advancing diagonal is a Pascal row modulo two,
with one zero between successive entries. -/
theorem diagonal_pascal (k : ℕ) :
    (∀ j : ℕ, diagonalCell (2 * k) (2 * (j : ℤ)) = decide (k.choose j % 2 = 1)) ∧
    (∀ j : ℕ, diagonalCell (2 * k) (2 * (j : ℤ) + 1) = false) := by
  induction k with
  | zero =>
    constructor
    · intro j
      cases j with
      | zero => decide
      | succ j =>
        simp [diagonalCell, normalizedCell, phase, OMA.S_oeis_a279142.cell]; omega
    · intro j
      simp [diagonalCell, normalizedCell, phase, OMA.S_oeis_a279142.cell]; omega
  | succ k ih =>
    constructor
    · intro j
      rw [pair_step]
      cases j with
      | zero =>
        change ((diagonalCell (2 * k) 0 || diagonalCell (2 * k) (-1)) ^^
          (diagonalCell (2 * k) (-1) || diagonalCell (2 * k) (-2))) = _
        rw [diagonal_negative _ (by decide : (-1 : ℤ) < 0),
          diagonal_negative _ (by decide : (-2 : ℤ) < 0)]
        simpa using ih.1 0
      | succ j =>
        rw [show 2 * ((j + 1 : ℕ) : ℤ) - 1 = 2 * (j : ℤ) + 1 by push_cast; ring,
          show 2 * ((j + 1 : ℕ) : ℤ) - 2 = 2 * (j : ℤ) by push_cast; ring,
          ih.1 (j + 1), ih.2 j, ih.1 j, Nat.choose_succ_succ]
        rw [Bool.eq_iff_iff]
        simp
        omega
    · intro j
      rw [pair_step, ih.2 j, show 2 * (j : ℤ) + 1 - 1 = 2 * (j : ℤ) by ring]
      have hleft : diagonalCell (2 * k) (2 * (j : ℤ) + 1 - 2) = false := by
        cases j with
        | zero => exact diagonal_negative _ (by decide)
        | succ j =>
          rw [show 2 * ((j + 1 : ℕ) : ℤ) + 1 - 2 = 2 * (j : ℤ) + 1 by push_cast; ring]
          exact ih.2 j
      rw [hleft]
      cases diagonalCell (2 * k) (2 * (j : ℤ)) <;> decide

private theorem diagonal_at_eight (m : ℕ) :
    diagonalCell (8 * m) 8 = decide (m % 2 = 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 2) (k := 2) (a := m) (b := 1)
  have hc : (4 * m).choose 4 % 2 = m % 2 := by
    simpa [Nat.ModEq] using h
  rw [show 8 * m = 2 * (4 * m) by omega]
  have hp := (diagonal_pascal (4 * m)).1 4
  rw [hc] at hp
  exact hp

/-- At transverse coordinate eight, the advancing diagonal flips at every
eight-generation shift from a multiple of eight. -/
theorem diagonal_eight_flips (m : ℕ) :
    diagonalCell (8 * m + 8) 8 ≠ diagonalCell (8 * m) 8 := by
  rw [show 8 * m + 8 = 8 * (m + 1) by omega, diagonal_at_eight, diagonal_at_eight]
  intro h
  have hp := Bool.eq_iff_iff.mp h
  simp at hp
  omega

/-- The flips persist in the original, uncomplemented board. -/
theorem cell_diagonal_eight_flips (m : ℕ) :
    OMA.S_oeis_a279142.cell 137 (8 * m + 8) ((8 * m : ℕ) : ℤ) 8 ≠
      OMA.S_oeis_a279142.cell 137 (8 * m) (((8 * m : ℕ) : ℤ) - 8) 8 := by
  intro h
  have hn := (normalizedCell_eq_iff (8 * m) 8 _ _ _ _ (by decide : Even 8)).mpr h
  apply diagonal_eight_flips m
  unfold diagonalCell
  have hx : (((8 * m + 8 : ℕ) : ℤ) - 8) = ((8 * m : ℕ) : ℤ) := by push_cast; ring
  simpa only [hx] using hn


#print axioms diagonal_pascal
#print axioms cell_diagonal_eight_flips

end A279142

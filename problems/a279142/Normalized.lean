import OMAStatements.S_oeis_a279142

namespace A279142

open OMA.S_oeis_a279142

def transition (code : ℕ) (c e w n s : Bool) : Bool :=
  code.testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

def phase (t : ℕ) : Bool := decide (t % 2 = 1)

/-- Complement the odd generations so the background stays off. -/
def normalizedCell (t : ℕ) (i j : ℤ) : Bool :=
  cell 137 t i j ^^ phase t

private theorem phase_succ (t : ℕ) : phase (t + 1) = !phase t := by
  unfold phase
  by_cases h : t % 2 = 1
  · have h' : (t + 1) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (t + 1) % 2 = 1 := by omega
    simp [h, h']

private theorem transition_normalizes (p c e w n s : Bool) :
    (transition 137 c e w n s ^^ !p) =
      transition (if p then 580 else 886) (c ^^ p) (e ^^ p) (w ^^ p) (n ^^ p) (s ^^ p) := by
  cases p <;> cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

/-- The normalized board alternates between two rules with a quiescent zero state. -/
theorem normalizedCell_succ (t : ℕ) (i j : ℤ) :
    normalizedCell (t + 1) i j =
      transition (if phase t then 580 else 886) (normalizedCell t i j)
        (normalizedCell t (i + 1) j) (normalizedCell t (i - 1) j)
        (normalizedCell t i (j + 1)) (normalizedCell t i (j - 1)) := by
  unfold normalizedCell
  rw [phase_succ]
  exact transition_normalizes _ _ _ _ _ _

/-- Even time shifts preserve cell equality under normalization. -/
theorem normalizedCell_eq_iff (t k : ℕ) (i j x y : ℤ) (hk : Even k) :
    normalizedCell (t + k) i j = normalizedCell t x y ↔
      cell 137 (t + k) i j = cell 137 t x y := by
  obtain ⟨r, hr⟩ := hk
  have hp : phase (t + k) = phase t := by
    unfold phase
    rw [show (t + k) % 2 = t % 2 by omega]
  unfold normalizedCell
  rw [hp, Bool.xor_left_inj]

private theorem zero_transition (p : Bool) :
    transition (if p then 580 else 886) false false false false false = false := by
  cases p <;> decide

/-- The normalized support lies in the Manhattan ball of radius equal to the generation. -/
theorem normalizedCell_outside (t : ℕ) (i j : ℤ)
    (h : t < i.natAbs + j.natAbs) : normalizedCell t i j = false := by
  induction t generalizing i j with
  | zero =>
    have hne : ¬ (i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    simp [normalizedCell, phase, cell, hne]
  | succ t ih =>
    have nearby (x : ℤ) :
        x.natAbs ≤ (x + 1).natAbs + 1 ∧ x.natAbs ≤ (x - 1).natAbs + 1 :=
      ⟨by simpa using Int.natAbs_sub_le (x + 1) 1,
       by simpa using Int.natAbs_add_le (x - 1) 1⟩
    obtain ⟨hie, hiw⟩ := nearby i
    obtain ⟨hjn, hjs⟩ := nearby j
    rw [normalizedCell_succ, ih i j (by omega), ih (i + 1) j (by omega),
      ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    exact zero_transition _

end A279142

#print axioms A279142.normalizedCell_outside

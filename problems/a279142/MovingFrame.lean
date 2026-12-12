import Normalized

namespace A279142

/-- Move one cell per generation in the positive horizontal direction. -/
def movingCell (t d : ℕ) (y : ℤ) : Bool :=
  normalizedCell t ((t : ℤ) - d) y

private theorem tip_transition (p : Bool) :
    transition (if p then 580 else 886) false false true false false = true := by
  cases p <;> decide

theorem normalized_tip (t : ℕ) : normalizedCell t (t : ℤ) 0 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Int.natCast_succ, normalizedCell_succ]
    have hm : (t : ℤ) + 1 - 1 = t := by omega
    rw [hm, ih]
    have h1 : ((t : ℤ) + 1).natAbs = t + 1 := by exact_mod_cast rfl
    have h2 : ((t : ℤ) + 1 + 1).natAbs = t + 2 := by exact_mod_cast rfl
    rw [normalizedCell_outside _ _ _ (by simp [h1]),
      normalizedCell_outside _ _ _ (by simp [h2]),
      normalizedCell_outside _ _ _ (by simp [h1]),
      normalizedCell_outside _ _ _ (by simp [h1])]
    exact tip_transition _

/-- A column at fixed depth is driven by the two shallower columns and its own previous value. -/
theorem movingCell_succ (t d : ℕ) (y : ℤ) :
    movingCell (t + 1) (d + 2) y =
      transition (if phase t then 580 else 886)
        (movingCell t (d + 1) y) (movingCell t d y) (movingCell t (d + 2) y)
        (movingCell t (d + 1) (y + 1)) (movingCell t (d + 1) (y - 1)) := by
  unfold movingCell
  rw [normalizedCell_succ]
  push_cast
  ring_nf

theorem movingCell_zero (t : ℕ) (y : ℤ) : movingCell t 0 y = decide (y = 0) := by
  by_cases hy : y = 0
  · subst y
    simpa [movingCell] using normalized_tip t
  · simp only [movingCell, Int.natCast_zero, sub_zero, decide_eq_false hy]
    exact normalizedCell_outside _ _ _ (by simpa using Int.natAbs_pos.mpr hy)

private def advanceBlock (f : ℕ → Bool → Bool) (t : ℕ) : ℕ → Bool → Bool
  | 0 => id
  | k + 1 => fun b => f (t + k) (advanceBlock f t k b)

private theorem block_value {f : ℕ → Bool → Bool} {v : ℕ → Bool}
    (hv : ∀ t, v (t + 1) = f t (v t)) (t k : ℕ) :
    v (t + k) = advanceBlock f t k (v t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, hv, ih, advanceBlock]

private theorem block_period {f : ℕ → Bool → Bool} {N P : ℕ}
    (h : ∀ t ≥ N, f (t + P) = f t) (t k : ℕ) (ht : N ≤ t) :
    advanceBlock f (t + P) k = advanceBlock f t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext b
    rw [advanceBlock, advanceBlock, show t + P + k = t + k + P by omega,
      h (t + k) (by omega), ih]

private theorem bool_three (g : Bool → Bool) (b : Bool) : g (g (g b)) = g b := by
  cases b <;> cases hf : g false <;> cases ht : g true <;> simp [hf, ht]

/-- With periodic forcing, a Boolean recurrence has at most one block of
transient behavior and its eventual period divides twice the forcing period. -/
theorem booleanPeriod {f : ℕ → Bool → Bool} {v : ℕ → Bool} {N P : ℕ}
    (hv : ∀ t, v (t + 1) = f t (v t))
    (hf : ∀ t ≥ N, f (t + P) = f t) {t : ℕ} (ht : N + P ≤ t) :
    v (t + 2 * P) = v t := by
  let s := t - P
  have hs : N ≤ s := by dsimp [s]; omega
  have he : s + P = t := by dsimp [s]; omega
  have h0 := block_value hv s P
  have h1 := block_value hv (s + P) P
  have h2 := block_value hv (s + P + P) P
  rw [block_period hf s P hs] at h1
  rw [block_period hf (s + P) P (by omega), block_period hf s P hs] at h2
  rw [show t + 2 * P = s + P + P + P by omega, h2, h1, h0, ← he]
  exact (bool_three _ _).trans h0.symm


private def forcing (d : ℕ) (y : ℤ) (t : ℕ) (b : Bool) : Bool :=
  transition (if phase t then 580 else 886) (movingCell t d y)
    (if d = 0 then false else movingCell t (d - 1) y) b
    (movingCell t d (y + 1)) (movingCell t d (y - 1))

private theorem forced_step (t d : ℕ) (y : ℤ) :
    movingCell (t + 1) (d + 1) y = forcing d y t (movingCell t (d + 1) y) := by
  cases d with
  | zero =>
    have hOut : normalizedCell t ((t : ℤ) + 1) y = false :=
      normalizedCell_outside _ _ _ (by
        have ha : ((t : ℤ) + 1).natAbs = t + 1 := by exact_mod_cast rfl
        omega)
    simpa [movingCell, forcing, Int.natCast_succ, hOut] using
      normalizedCell_succ t (t : ℤ) y
  | succ d =>
    have h := movingCell_succ t d y
    simpa [forcing, Nat.succ_ne_zero, Nat.succ_sub_one] using h

/-- The on-axis cell immediately behind the advancing tip follows the phase. -/
theorem movingCell_axis_one (t : ℕ) : movingCell t 1 0 = phase t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [forced_step t 0 0, ih, phase_succ]
    unfold forcing
    simp only [movingCell_zero, if_true]
    cases phase t <;> decide

/-- At every fixed depth from the eastern tip, the column is eventually
periodic. The same threshold and period work for every transverse coordinate
and all shallower columns. -/
theorem movingCell_eventually_periodic (d : ℕ) :
    ∀ t ≥ 2 ^ (d + 1), ∀ e ≤ d, ∀ y : ℤ,
      movingCell (t + 2 ^ (d + 1)) e y = movingCell t e y := by
  induction d with
  | zero =>
    intro t _ e he y
    have : e = 0 := by omega
    subst e
    simp only [movingCell_zero]
  | succ d ih =>
    let P := 2 ^ (d + 1)
    have hpow : 2 ^ (d + 1 + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; omega
    rw [hpow]
    intro t ht e he y
    by_cases hel : e ≤ d
    · have h₁ := ih t (show P ≤ t by omega) e hel y
      have h₂ := ih (t + P) (show P ≤ t + P by omega) e hel y
      change movingCell (t + P) e y = movingCell t e y at h₁
      change movingCell (t + P + P) e y = movingCell (t + P) e y at h₂
      rw [show t + 2 * P = t + P + P by omega, h₂, h₁]
    · have heq : e = d + 1 := by omega
      subst e
      refine booleanPeriod (f := forcing d y) (v := fun u => movingCell u (d + 1) y)
        (N := P) (P := P) (t := t) (fun u => forced_step u d y) ?_ (by omega)
      intro u hu
      have hEven : P % 2 = 0 := by
        dsimp [P]
        rw [pow_succ]
        omega
      have hphase : phase (u + P) = phase u := by unfold phase; rw [show (u + P) % 2 = u % 2 by omega]
      have hDepth (q : ℕ) (hq : q ≤ d) (z : ℤ) :
          movingCell (u + P) q z = movingCell u q z := ih u hu q hq z
      funext b
      unfold forcing
      rw [hphase, hDepth d (by omega) y, hDepth (d - 1) (by omega) y,
        hDepth d (by omega) (y + 1), hDepth d (by omega) (y - 1)]

/-- The same period bound holds for the states of the original rule. -/
theorem cell_eventually_periodic_in_frame (d t : ℕ) (ht : 2 ^ (d + 1) ≤ t) (y : ℤ) :
    OMA.S_oeis_a279142.cell 137 (t + 2 ^ (d + 1)) ((↑(t + 2 ^ (d + 1)) : ℤ) - d) y =
      OMA.S_oeis_a279142.cell 137 t ((t : ℤ) - d) y := by
  have he : Even (2 ^ (d + 1)) := ⟨2 ^ d, by rw [pow_succ]; omega⟩
  apply (normalizedCell_eq_iff t _ _ _ _ _ he).mp
  exact movingCell_eventually_periodic d t ht d le_rfl y

#print axioms cell_eventually_periodic_in_frame

end A279142

import BoundaryCoreSlim
import Mathlib.Tactic.Tauto

namespace OMA.S_oeis_a383586

theorem one_move_obstruction (a : State) (positive : ∀ i, 0 < a i)
    (distinct : Function.Injective a) : ¬ canEmptyWithin 1 a := by
  rintro (⟨i, hi⟩ | ⟨b, ⟨i, j, hne, hle, rfl⟩, k, hk⟩)
  · exact (Nat.ne_of_gt (positive i)) hi
  · by_cases hkj : k = j
    · subst k
      simp at hk
      exact hne (distinct (by omega))
    · by_cases hki : k = i
      · subst k
        simp [Function.update_of_ne hkj, Nat.ne_of_gt (positive i)] at hk
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki,
          Nat.ne_of_gt (positive k)] at hk

set_option maxHeartbeats 1500000 in
theorem canEmptyWithin_one_iff (a : State) :
    canEmptyWithin 1 a ↔ hasZero a ∨ ∃ i j : Fin 4, i ≠ j ∧ a i = a j := by
  constructor
  · intro reach
    by_cases hz : hasZero a
    · exact Or.inl hz
    · right
      by_contra he
      apply one_move_obstruction a _ _ reach
      · intro i
        exact Nat.pos_of_ne_zero fun eq => hz ⟨i, eq⟩
      · intro i j eq
        by_contra hne
        exact he ⟨i, j, hne, eq⟩
  · rintro (zero | ⟨i, j, distinct, eq⟩)
    · exact Or.inl zero
    · refine Or.inr ⟨_, ⟨i, j, distinct, le_of_eq eq, rfl⟩, j, ?_⟩
      simp [eq]

def oneMoveCheck (a : State) : Bool :=
  let w := a 0
  let x := a 1
  let y := a 2
  let z := a 3
  (w == 0) || (x == 0) || (y == 0) || (z == 0) ||
    (w == x) || (w == y) || (w == z) || (x == y) || (x == z) || (y == z)

theorem oneMoveCheck_spec (a : State) : oneMoveCheck a = true ↔ canEmptyWithin 1 a := by
  rw [canEmptyWithin_one_iff]
  simp only [oneMoveCheck, Bool.or_eq_true, beq_iff_eq, hasZero]
  constructor
  · intro h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
    · exact Or.inl ⟨3, h⟩
    · exact Or.inr ⟨0, 1, by decide, h⟩
    · exact Or.inr ⟨0, 2, by decide, h⟩
    · exact Or.inr ⟨0, 3, by decide, h⟩
    · exact Or.inr ⟨1, 2, by decide, h⟩
    · exact Or.inr ⟨1, 3, by decide, h⟩
    · exact Or.inr ⟨2, 3, by decide, h⟩
  · rintro (⟨i, h⟩ | ⟨i, j, distinct, h⟩)
    · fin_cases i <;> tauto
    · fin_cases i <;> fin_cases j <;> simp_all

def canEmptyCheckFast : ℕ → State → Bool
  | 0, a => decide (∃ i : Fin 4, a i = 0)
  | 1, a => oneMoveCheck a
  | d + 2, a =>
    decide (∃ i : Fin 4, a i = 0) ||
      (List.finRange 4).any fun i =>
        (List.finRange 4).any fun j =>
          decide (i ≠ j ∧ a i ≤ a j) &&
            canEmptyCheckFast (d + 1)
              (Function.update (Function.update a i (2 * a i)) j (a j - a i))

theorem canEmptyCheckFast_spec (d : ℕ) (a : State) :
    canEmptyCheckFast d a = true ↔ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => simp [canEmptyCheckFast, canEmptyWithin, hasZero]
  | succ d ih =>
    cases d with
    | zero => exact oneMoveCheck_spec a
    | succ d =>
      simp only [canEmptyCheckFast, canEmptyWithin, hasZero, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, ih, pour]
      constructor
      · rintro (zero | ⟨i, j, legal, reachable⟩)
        · exact Or.inl zero
        · exact Or.inr ⟨_, ⟨i, j, legal.1, legal.2, rfl⟩, reachable⟩
      · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
        · exact Or.inl zero
        · exact Or.inr ⟨i, j, ⟨distinct, ordered⟩, reachable⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
#time private theorem depthSix594_checked : canEmptyCheckFast 6 ![99, 137, 143, 215] = false := by decide +kernel

theorem depthSix594_direct : ¬ diameterAtMost 594 6 := by
  intro upper
  have reached := upper ![99, 137, 143, 215] (by decide)
  have accepts := (canEmptyCheckFast_spec _ _).mpr reached
  rw [depthSix594_checked] at accepts
  contradiction

end OMA.S_oeis_a383586

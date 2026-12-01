namespace OMA.S_oeis_a383586

def canEmptyCheck : ℕ → State → Bool
  | 0, a => decide (∃ i : Fin 4, a i = 0)
  | d + 1, a =>
    decide (∃ i : Fin 4, a i = 0) ||
      (List.finRange 4).any fun i =>
        (List.finRange 4).any fun j =>
          decide (i ≠ j ∧ a i ≤ a j) &&
            canEmptyCheck d
              (Function.update (Function.update a i (2 * a i)) j (a j - a i))

theorem canEmptyCheck_spec (d : ℕ) (a : State) :
    canEmptyCheck d a = true ↔ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => simp [canEmptyCheck, canEmptyWithin, hasZero]
  | succ d ih =>
    simp only [canEmptyCheck, canEmptyWithin, hasZero, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, ih, pour]
    constructor
    · rintro (zero | ⟨i, j, legal, reachable⟩)
      · exact Or.inl zero
      · exact Or.inr ⟨_, ⟨i, j, legal.1, legal.2, rfl⟩, reachable⟩
    · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
      · exact Or.inl zero
      · exact Or.inr ⟨i, j, ⟨distinct, ordered⟩, reachable⟩

end OMA.S_oeis_a383586

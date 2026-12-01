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

theorem canEmptyWithin_scale (d k : ℕ) (hk : 0 < k) (a : State) :
    canEmptyWithin d (fun i => k * a i) ↔ canEmptyWithin d a := by
  have zero_iff (s : State) : hasZero (fun i => k * s i) ↔ hasZero s := by
    simp [hasZero, Nat.ne_of_gt hk]
  have scale_update (s : State) (i : Fin 4) (v : ℕ) :
      Function.update (fun j => k * s j) i (k * v) =
        fun j => k * Function.update s i v j := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  induction d generalizing a with
  | zero => exact zero_iff a
  | succ d ih =>
    simp only [canEmptyWithin, zero_iff, pour]
    constructor
    · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
      · exact Or.inl zero
      · rw [mul_left_comm 2 k, ← Nat.mul_sub, scale_update, scale_update] at reachable
        exact Or.inr ⟨_, ⟨i, j, distinct, (Nat.mul_le_mul_left_iff hk).mp ordered, rfl⟩,
          (ih _).mp reachable⟩
    · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
      · exact Or.inl zero
      · refine Or.inr ⟨_, ⟨i, j, distinct, Nat.mul_le_mul_left k ordered, rfl⟩, ?_⟩
        rw [mul_left_comm 2 k, ← Nat.mul_sub, scale_update, scale_update]
        exact (ih _).mpr reachable

theorem not_diameterAtMost_scale (S d k : ℕ) (hk : 0 < k)
    (h : ¬ diameterAtMost S d) : ¬ diameterAtMost (k * S) d := by
  intro scaled
  apply h
  intro a ha
  apply (canEmptyWithin_scale d k hk a).mp
  apply scaled
  simpa [total, Finset.mul_sum] using congrArg (k * ·) ha

end OMA.S_oeis_a383586

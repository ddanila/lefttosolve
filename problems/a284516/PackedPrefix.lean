import DiagramPreimage
import LocalDigits

namespace PackedPrefix

open DiagramPreimage LocalDigits

theorem age_bound (digits : ℕ → ℕ) (n digit : ℕ) :
    recentAge digits n digit ≤ digit + 1 := by
  rcases recentAge_spec digits n digit with ⟨zero, _⟩ | ⟨copy, _⟩
  · simp [zero]
  · exact copy.2.1

/-- A present copy is pending exactly when it has no left partner. -/
noncomputable def pending (digits : ℕ → ℕ) (n digit : ℕ) : Bool := by
  classical
  exact decide (0 < recentAge digits n digit ∧
    ¬ HasLeftPartner digits n digit (recentAge digits n digit))

theorem pending_absent (digits : ℕ → ℕ) (n digit : ℕ)
    (absent : recentAge digits n digit = 0) : pending digits n digit = false := by
  simp [pending, absent]

theorem pending_false_iff (digits : ℕ → ℕ) (n digit : ℕ)
    (present : 0 < recentAge digits n digit) :
    pending digits n digit = false ↔ HasLeftPartner digits n digit (recentAge digits n digit) := by
  classical
  simp [pending, present]

noncomputable def field (digits : ℕ → ℕ) (n : ℕ) (i : Fin 10) :
    Fin (digitWidth i.val) :=
  packDigit i.val (recentAge digits n i.val) (pending digits n i.val) (age_bound digits n i.val)

noncomputable def context (digits : ℕ → ℕ) (n : ℕ) : Fields digitWidth 10 :=
  Fields.ofFn 10 (field digits n)

private theorem recentAge_congr (left right : ℕ → ℕ) (n digit : ℕ)
    (agree : ∀ i < n, left i = right i) : recentAge left n digit = recentAge right n digit := by
  have prior (age : ℕ) : PriorCopy left n digit age ↔ PriorCopy right n digit age := by
    constructor
    · rintro ⟨positive, bounded, inRange, same⟩
      exact ⟨positive, bounded, inRange, (agree _ (by omega)).symm.trans same⟩
    · rintro ⟨positive, bounded, inRange, same⟩
      exact ⟨positive, bounded, inRange, (agree _ (by omega)).trans same⟩
  rcases recentAge_spec left n digit with ⟨lZero, lMissing⟩ | ⟨lCopy, lMin⟩ <;>
    rcases recentAge_spec right n digit with ⟨rZero, rMissing⟩ | ⟨rCopy, rMin⟩
  · exact lZero.trans rZero.symm
  · exact (lMissing ⟨_, (prior _).mpr rCopy⟩).elim
  · exact (rMissing ⟨_, (prior _).mp lCopy⟩).elim
  · exact Nat.le_antisymm (lMin _ ((prior _).mpr rCopy)) (rMin _ ((prior _).mp lCopy))

/-- The packed context at a boundary depends only on the prefix
already read. -/
theorem context_congr (left right : ℕ → ℕ) (n : ℕ)
    (agree : ∀ i < n, left i = right i) : context left n = context right n := by
  have sameField (i : Fin 10) : field left n i = field right n i := by
    have age := recentAge_congr left right n i.val agree
    have flag : pending left n i.val = pending right n i.val := by
      by_cases absent : recentAge left n i.val = 0
      · exact (pending_absent left n i.val absent).trans
          (pending_absent right n i.val (age.symm.trans absent)).symm
      · have positive : 0 < recentAge left n i.val := Nat.pos_of_ne_zero absent
        have positive' : 0 < recentAge right n i.val := age ▸ positive
        have partner : HasLeftPartner left n i.val (recentAge left n i.val) ↔
            HasLeftPartner right n i.val (recentAge right n i.val) := by
          unfold HasLeftPartner
          rw [← age]
          constructor
          · rintro ⟨room, same⟩
            exact ⟨room, (agree _ (by omega)).symm.trans same⟩
          · rintro ⟨room, same⟩
            exact ⟨room, (agree _ (by omega)).trans same⟩
        have equivalent := (pending_false_iff left n i.val positive).trans
          (partner.trans (pending_false_iff right n i.val positive').symm)
        exact Bool.eq_iff_iff.mpr (by simpa using equivalent.not)
    apply Fin.ext
    simp [field, packDigit, age, flag]
  unfold context
  rw [funext sameField]

/-- At a legal prefix, acceptance by the packed transition is exactly
the nearest-copy check for the digit being appended. -/
theorem move_isSome_iff (digits : ℕ → ℕ) (n : ℕ)
    (decimal : digits n < 10) (prefixLegal : ∀ i < n, ChecksAt digits i) :
    (move (digitFieldMap ⟨digits n, decimal⟩) (context digits n)).isSome = true ↔
      ChecksAt digits n := by
  rw [checksAt_iff_latest digits n prefixLegal]
  change (move (digitFieldMap ⟨digits n, decimal⟩)
    (Fields.ofFn 10 (fun i => packDigit i.val (recentAge digits n i.val)
      (pending digits n i.val) (age_bound digits n i.val)))).isSome = true ↔ _
  rw [decimal_move_isSome_iff _ _ _ _ (fun i => pending_absent digits n i.val)]
  constructor
  · rintro ⟨cooldown, deadlines⟩
    refine ⟨decimal, cooldown, ?_⟩
    intro digit other due
    have bound : digit < 10 := by
      rcases recentAge_spec digits n digit with ⟨zero, _⟩ | ⟨copy, _⟩
      · omega
      · have past : n - recentAge digits n digit < n := by
          have := copy.1
          have := copy.2.2.1
          omega
        simpa [copy.2.2.2] using (prefixLegal _ past).1
    have paired := deadlines ⟨digit, bound⟩ (fun h => other (congrArg Fin.val h)) due
    have partner := (pending_false_iff digits n digit (by omega)).mp paired
    simpa [HasLeftPartner, due] using partner
  · intro legal
    refine ⟨legal.2.1, ?_⟩
    intro i other due
    have distinct : i.val ≠ digits n := fun h => other (Fin.ext h)
    apply (pending_false_iff digits n i.val (by omega)).mpr
    simpa [HasLeftPartner, due] using legal.2.2 i.val distinct due

/-- A legal append produces the packed context of the extended prefix. -/
theorem move_eq_next (digits : ℕ → ℕ) (n : ℕ)
    (prefixLegal : ∀ i < n, ChecksAt digits i) (legal : ChecksAt digits n) :
    move (digitFieldMap ⟨digits n, legal.1⟩) (context digits n) =
      some (context digits (n + 1)) := by
  let chosen : Fin 10 := ⟨digits n, legal.1⟩
  apply (move_ofFn_iff (digitFieldMap chosen) 10 (field digits n) (field digits (n + 1))).mpr
  intro i
  unfold field
  by_cases same : i = chosen
  · subst i
    change digitFieldMap chosen (digits n) _ = _
    rw [digitFieldMap_chosen chosen _ _ _ (pending_absent digits n (digits n))]
    have ageOne := recentAge_append_chosen digits n (digits n) rfl
    have paired := (pending_false_iff digits (n + 1) (digits n) (by omega)).trans
      (selected_left_partner digits n prefixLegal legal)
    rcases ((checksAt_iff_latest digits n prefixLegal).mp legal).2.1 with zero | due
    · have unpaired : pending digits (n + 1) (digits n) = true := by
        cases h : pending digits (n + 1) (digits n)
        · have := paired.mp h
          omega
        · rfl
      simp [chosen, zero, ageOne, unpaired, packDigit]
    · simp [chosen, due, ageOne, paired.mpr due, packDigit]
  · have other : i.val ≠ digits n := fun h => same (Fin.ext h)
    rw [digitFieldMap_other chosen _ _ _ other _ (pending_absent digits n i.val)]
    have noDeadline : ¬ (recentAge digits n i.val = i.val + 1 ∧ pending digits n i.val = true) := by
      rintro ⟨due, flag⟩
      have partner := ((checksAt_iff_latest digits n prefixLegal).mp legal).2.2 i.val other due
      have cleared := (pending_false_iff digits n i.val (by omega)).mpr
        (by simpa [HasLeftPartner, due] using partner)
      simp [cleared] at flag
    rw [if_neg noDeadline]
    have ageUpdate := recentAge_append_other digits n i.val (Ne.symm other)
    by_cases keep : 0 < recentAge digits n i.val ∧ recentAge digits n i.val < i.val + 1
    · rw [dif_pos keep] at ⊢
      rw [if_pos keep] at ageUpdate
      have flag := retained_left_partner digits n i.val (Ne.symm other) keep
      have sameFlag : pending digits (n + 1) i.val = pending digits n i.val := by
        have equivalent := (pending_false_iff digits (n + 1) i.val (by omega)).trans
          (flag.trans (pending_false_iff digits n i.val keep.1).symm)
        exact Bool.eq_iff_iff.mpr (by simpa using equivalent.not)
      simp [packDigit, ageUpdate, sameFlag]
    · rw [dif_neg keep, if_neg keep] at *
      simp [packDigit, ageUpdate, pending_absent digits (n + 1) i.val ageUpdate]

end PackedPrefix

import OMAStatements.S_mo_259824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  have c : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 ^ 1 := by
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
    rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact h 2 ⊤ (fun a b => ⟨Equiv.swap a b, trivial, Equiv.swap_apply_left a b⟩)
    (IsPGroup.of_card c).isNilpotent (Equiv.swap 0 1) trivial ⟨0, 1, by decide, rfl⟩

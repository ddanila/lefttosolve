import Mathlib

namespace MO495690

open OMA.S_mo_495690

abbrev Centralizer := Subgroup.centralizer (Set.range chiefRep)

noncomputable def endUnits : Fˣ ≃* (Module.End F F)ˣ :=
  Units.mapEquiv (MulOpposite.opMulEquiv.trans (RingEquiv.moduleEndSelf F).toMulEquiv)

noncomputable def centralizerUnits : Fˣ ≃* Centralizer := by
  let f : Fˣ →* Centralizer :=
    { toFun := fun u => ⟨endUnits u, by
        intro z _
        obtain ⟨v, rfl⟩ := endUnits.surjective z
        rw [← map_mul, ← map_mul, mul_comm u v]⟩
      map_one' := Subtype.ext (map_one endUnits)
      map_mul' := fun u v => Subtype.ext (map_mul endUnits u v) }
  apply MulEquiv.ofBijective f
  refine ⟨fun _ _ h => endUnits.injective (congrArg Subtype.val h), ?_⟩
  intro z
  obtain ⟨u, hu⟩ := endUnits.surjective z.val
  exact ⟨u, Subtype.ext hu⟩

theorem centralizer_card : Nat.card Centralizer = 196 := by
  rw [← Nat.card_congr centralizerUnits.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]

theorem exists_hall :
    ∃ C : Subgroup Centralizer,
      Nat.card C = 49 ∧ IsCyclic C ∧ IsHallPiSubgroup (IsPiPrime 7 197 (Module.finrank F F)) C := by
  let _ : IsCyclic Centralizer := isCyclic_of_surjective centralizerUnits centralizerUnits.surjective
  let _ : Finite Centralizer := Nat.finite_of_card_ne_zero (by rw [centralizer_card]; decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Centralizer)
  let C := Subgroup.zpowers (g^4)
  have hc : Nat.card C = 49 := by
    change Nat.card (Subgroup.zpowers (g^4)) = 49
    rw [Nat.card_zpowers, orderOf_pow, hg, centralizer_card]
    decide
  have hi := C.card_mul_index
  rw [hc, centralizer_card] at hi
  have hi' : C.index = 4 := by omega
  refine ⟨C, hc, inferInstance, ?_, ?_⟩
  · intro r hr hd
    rw [hc, show (49 : ℕ) = 7^2 by decide] at hd
    have hr7 := hr.dvd_of_dvd_pow hd
    have he := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hr7
    rcases he with h | rfl
    · exact (hr.ne_one h).elim
    · simp [IsPiPrime, Module.finrank_self]
      decide
  · intro r hr hd hp
    rw [hi', show (4 : ℕ) = 2^2 by decide] at hd
    have hr2 := hr.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr2 with h | rfl
    · exact hr.ne_one h
    · exact (by decide : ¬ 7 ≤ 2) hp.2.2

end MO495690

open MO495690

set_option maxRecDepth 1024 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495690.main) := by
  intro h
  obtain ⟨C, hcard, hcyc, hhall⟩ := exists_hall
  obtain ⟨H, _, _, S, D, ι, hι, hFrob, hK, ⟨e⟩⟩ :=
    @h 7 197 (by decide) (by decide) (inferInstance : Fact (Nat.Prime 197)) (by decide) (by decide)
      Source inferInstance inferInstance srcK srcP source_isFrobenius srcK_sylow srcP_cyclic srcP_card
      srcA ⊥ inferInstance srcA_chief F inferInstance inferInstance inferInstance chiefRep chiefEquiv chiefRep_spec C hhall hcyc
  let _ : S.Normal := hFrob.1
  exact no_embedding_of_card49 S D ι hι hK hFrob.2.2.2.1.symm
    (by rw [sup_comm]; exact hFrob.2.2.2.2.1)
    (isCyclic_of_surjective e.symm e.symm.surjective)
    ((Nat.card_congr e.toEquiv).trans hcard)

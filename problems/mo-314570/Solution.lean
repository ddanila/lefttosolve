import OMAStatements.S_mo_314570
import «problems».«mo-314570».WitnessExt

open CategoryTheory CategoryTheory.Limits MO314570 OMA.S_mo_314570

theorem OMA.solution : type_of% @OMA.S_mo_314570.main := by
  let k := WitnessField
  let A := WitnessAlgebra
  classical
  refine ⟨k, A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let e : Fin 4 ≃ Bool × Bool :=
    (Fintype.equivFinOfCardEq (α := Bool × Bool) (by decide : Fintype.card (Bool × Bool) = 4)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · let S (i : Fin 4) := witnessColumn k (e i)
    refine ⟨4, S, ?_, ?_, ?_⟩
    · intro i
      exact ⟨(witnessColumn_indec k (e i)).1, fun Y Z ⟨t⟩ => (witnessColumn_indec k (e i)).2 Y Z t⟩
    · intro i j h
      exact ⟨fun t => h (e.injective (witnessColumn_eq_of_iso k t))⟩
    · exact ⟨witnessRegularColumns k ≪≫ (biproduct.isoCoproduct _).symm ≪≫
        biproduct.whiskerEquiv (f := witnessColumn k) (g := S) e.symm
          (fun q => eqToIso (congrArg (witnessColumn k) (e.apply_symm_apply q))) ≪≫
        biproduct.isoCoproduct S⟩
  · intro n hn S hs h
    let i : Fin n := ⟨0, hn⟩
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
    let l : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩
    have : Simple (S i) := hs i
    have : Simple (S j) := hs j
    exact witnessExt_no_two k (S i) (S j) (S l) (h i) (h j)
  · let S (i : Fin 4) := witnessVertex k (e i)
    refine ⟨4, S, by decide, fun i => witnessVertex_simple k (e i), ?_, ?_⟩
    · intro i j h
      exact ⟨fun t => h (e.injective (witnessVertex_eq_of_iso k t))⟩
    · intro M h
      obtain ⟨q, ⟨t⟩⟩ := witnessVertex_exhaustive k M
      exact ⟨e.symm q, ⟨t ≪≫ eqToIso (congrArg (witnessVertex k) (e.apply_symm_apply q).symm)⟩⟩
  · intro B _ _ _ hB hE
    obtain ⟨n, S, hS, hDistinct, ⟨s⟩⟩ := hB
    letI := HasDerivedCategory.standard (ModuleCat.{_} A)
    letI := HasDerivedCategory.standard (ModuleCat.{_} B)
    letI := HasDerivedCategory.standard (ModuleCat.{_} (OneArrow k))
    obtain ⟨E⟩ := hE
    have hIndec (i : Fin n) : Indecomposable (S i) :=
      ⟨(hS i).1, fun Y Z t => (hS i).2 Y Z ⟨t⟩⟩
    obtain ⟨r⟩ := basicAlgebra_eq_two_triangular k 2 B S hIndec hDistinct s E.symm
    exact ⟨r.symm⟩

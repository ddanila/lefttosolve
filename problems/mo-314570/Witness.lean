import «problems».«mo-314570».Scalars

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u

/-- The prime field lifted to the universe of the witness. -/
abbrev WitnessPrime := ULift.{u} (ZMod 2)

/-- The coefficient field of the two-block witness. -/
abbrev WitnessField := AlgebraicClosure WitnessPrime.{u}

instance : Algebra.IsIntegral (ZMod 2) WitnessField.{u} := by
  have : Module.Finite (ZMod 2) WitnessPrime.{u} :=
    Module.Finite.of_surjective (Algebra.linearMap (ZMod 2) WitnessPrime.{u})
      fun x => ⟨x.down, rfl⟩
  have := Algebra.IsIntegral.of_finite (ZMod 2) WitnessPrime.{u}
  exact Algebra.IsIntegral.trans (A := WitnessPrime.{u}) (B := WitnessField.{u})

abbrev WitnessAlgebra := OneArrow WitnessField.{u} × OneArrow WitnessField.{u}



variable (k : Type u) [Field k]

/-- Restricting scalars on the module of an arrow recovers the original
coefficient vector space of its two coordinates. -/
def arrowModuleCoefficientEquiv {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) :
    (arrowModule f : Type u) ≃ₗ[k] W × V :=
  { Equiv.refl (W × V) with
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => arrowAction_scalar f a x }

theorem arrowTargetSimple_isSimple : Simple (arrowTargetSimple k) := by
  apply simple_of_finrank_eq_one (k := k)
  rw [(arrowModuleCoefficientEquiv k (0 : PUnit.{u+1} →ₗ[k] k)).finrank_eq,
    Module.finrank_prod, Module.finrank_self, Module.finrank_eq_zero_of_subsingleton, add_zero]

theorem arrowSourceSimple_isSimple : Simple (arrowSourceSimple k) := by
  apply simple_of_finrank_eq_one (k := k)
  rw [(arrowModuleCoefficientEquiv k (0 : k →ₗ[k] PUnit.{u+1})).finrank_eq,
    Module.finrank_prod, Module.finrank_eq_zero_of_subsingleton, Module.finrank_self, zero_add]

theorem arrowIdentity_not_simple : ¬Simple (arrowIdentity k) := by
  intro h
  have : Mono (targetToIdentity k) := (arrowSimpleSequence_shortExact k).mono_f
  have hIso : IsIso (targetToIdentity k) :=
    isIso_of_mono_of_nonzero (targetToIdentity_ne_zero k)
  exact identityToSource_ne_zero k ((cancel_epi (targetToIdentity k)).mp (by
    simp [targetToSource_eq_zero]))

/-- The arrow algebra has precisely the two vertex simples. -/
theorem oneArrow_simple_classification (M : ModuleCat.{u} (OneArrow k)) [Simple M] :
    Nonempty (M ≅ arrowTargetSimple k) ∨ Nonempty (M ≅ arrowSourceSimple k) := by
  obtain ⟨i, T, ⟨e⟩⟩ := standardArrowModule_exists_summand k M (Simple.not_isZero M)
  let f : standardArrowModule k i ⟶ M := biprod.inl ≫ e.inv
  have hf : f ≠ 0 := by
    intro hz
    apply standardArrowModule_not_isZero k i
    apply (IsZero.iff_id_eq_zero _).mpr
    have := congrArg (fun g : standardArrowModule k i ⟶ M => g ≫ e.hom ≫ biprod.fst) hz
    simpa [f] using this
  have : IsIso f := isIso_of_mono_of_nonzero hf
  let t := (asIso f).symm
  fin_cases i
  · exact Or.inl ⟨t⟩
  · exact (arrowIdentity_not_simple k ((Simple.iff_of_iso t).mp inferInstance)).elim
  · exact Or.inr ⟨t⟩

end MO314570

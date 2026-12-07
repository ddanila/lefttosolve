import OMAStatements.S_mo_370559

open CategoryTheory

namespace MO370559Small
universe v

/-- A derived hom universe smaller than the module universe forces the ring to be trivial. -/
theorem ring_subsingleton (R : Type (v+1)) [Ring R]
    [HasDerivedCategory.{v} (ModuleCat.{v+1} R)] : Subsingleton R := by
  classical
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact hr
  · let M := (Type v) →₀ R
    let F := DerivedCategory.singleFunctor.{v,v+1,v+2} (ModuleCat.{v+1} R) 0
    let toModule (i : Type v) :
        ModuleCat.of R R ⟶ ModuleCat.of R M :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M (Finsupp.single i 1))
    let E : Type v := F.obj (ModuleCat.of R R) ⟶ F.obj (ModuleCat.of R M)
    let f : (Type v) → E := fun i => F.map (toModule i)
    have injective : Function.Injective f := by
      intro i j h
      have h' : toModule i = toModule j := F.map_injective h
      have e : (Finsupp.single i (1 : R) : M) = Finsupp.single j 1 := by
        simpa [toModule] using congrArg (fun f => f.hom (1 : R)) h'
      by_contra hn
      have ev : (Finsupp.single i (1 : R)) i = (Finsupp.single j (1 : R)) i :=
        congrArg (fun g : M => g i) e
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hn] at ev
      exact one_ne_zero ev
    let smallE : Small.{v} E := ⟨⟨E, ⟨Equiv.refl E⟩⟩⟩
    exact (not_small_type.{v,v}
      (@small_of_injective.{v,v,v+1} (Type v) E smallE f injective)).elim

theorem zero_hereditary (R : Type (v+1)) [Ring R] [Subsingleton R] :
    OMA.S_mo_370559.IsLeftHereditary R := by
  intro M
  have hz : Limits.IsZero M := ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => by
    have zero_eq_one : (0 : R) = 1 := Subsingleton.elim _ _
    calc
      x = (1 : R) • x := (one_smul R x).symm
      _ = 0 := by rw [← zero_eq_one, zero_smul]
      _ = (1 : R) • y := by rw [← zero_eq_one, zero_smul]
      _ = y := one_smul R y⟩
  let : Projective M := hz.projective
  exact hasProjectiveDimensionLT_of_ge M 1 2 (by decide)

/-- The original catalogue statement is true at this choice of its four localization universes. -/
theorem low_claim : type_of% @OMA.S_mo_370559.main.{v+1,v,v,v,v} := by
  intro V A _ _ _ _ Q idx r k F _ _ hk hf _
  let Bk := OMA.S_mo_370559.QuiverAlgebra k Q r
  let Bf := OMA.S_mo_370559.QuiverAlgebra F Q r
  let : Subsingleton Bk := ring_subsingleton Bk
  let : Subsingleton Bf := ring_subsingleton Bf
  have kFin : Module.Finite k Bk := Module.Finite.of_finite
  have fFin : Module.Finite F Bf := Module.Finite.of_finite
  exact ⟨fun _ => ⟨Bf, inferInstance, inferInstance, fFin, inferInstance, hf,
      zero_hereditary Bf, ⟨CategoryTheory.Equivalence.refl⟩⟩,
    fun _ => ⟨Bk, inferInstance, inferInstance, kFin, inferInstance, hk,
      zero_hereditary Bk, ⟨CategoryTheory.Equivalence.refl⟩⟩⟩

#print axioms low_claim
end MO370559Small

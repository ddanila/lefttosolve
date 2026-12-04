import FiltrationDimension
import LayerDimension
import Reflection

namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
private theorem mapped_dimension_bound {R S : Type u} [Ring R] [Ring S]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.IsEquivalence] [F.Additive]
    (d : ℕ) : ∀ X : ModuleCat.{u} R, HasProjectiveDimensionLE X d →
      HasProjectiveDimensionLE (F.obj X) d := by
  induction d with
  | zero =>
    intro X h
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    exact Functor.PreservesProjectiveObjects.projective_obj h
  | succ d ih =>
    intro X h
    let P := Projective.over X
    let e := Projective.π X
    have he := (ModuleCat.epi_iff_surjective e).mp inferInstance
    let T := e.hom.shortComplexKer
    have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer he
    have hP : Projective T.X₂ := Projective.projective_over X
    have hker : HasProjectiveDimensionLE T.X₁ d :=
      (hT.hasProjectiveDimensionLT_X₃_iff d hP).mp h
    have hF : Projective (F.obj T.X₂) := Functor.PreservesProjectiveObjects.projective_obj hP
    exact ((hT.map_of_exact F).hasProjectiveDimensionLT_X₃_iff d hF).mpr (ih T.X₁ hker)

theorem right_global_dimension_le_four (X : ModuleCat.{u} (OppositeAlgebra K)) :
    HasProjectiveDimensionLE X 4 := by
  apply hasProjectiveDimensionLE_of_vertex_layers K
  intro q
  exact supported_hasProjectiveDimensionLE K _ q (vertexTail_layer_support K q)

theorem left_global_dimension_le_four (X : ModuleCat.{u} (CounterexampleAlgebra K)) :
    HasProjectiveDimensionLE X 4 := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (reflectionEquiv K).symm.toRingEquiv
  let : HasProjectiveDimensionLE (E.inverse.obj (E.functor.obj X)) 4 :=
    mapped_dimension_bound E.inverse 4 _ (right_global_dimension_le_four K _)
  let e : E.inverse.obj (E.functor.obj X) ≅ X := (E.unitIso.app X).symm
  exact hasProjectiveDimensionLT_of_iso e 5

end MO300462

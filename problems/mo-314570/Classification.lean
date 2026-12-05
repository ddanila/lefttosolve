import «problems».«mo-314570».Arrow
import «problems».«mo-314570».DerivedSplit

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u

/-- Each indecomposable in the unbounded derived category of the
one-arrow algebra is a stalk of one of the three standard modules. -/
theorem oneArrowDerivedIndecomposable_isStalk (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (X : DerivedCategory (ModuleCat.{u} (OneArrow k))) (hX : Indecomposable X) :
    ∃ (n : ℤ) (i : Fin 3), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{u} (OneArrow k)) (ComplexShape.up ℤ) n).obj
        (standardArrowModule k i))) :=
  derivedIndecomposable_isStalk oneArrowModule_projective_resolution
    (standardArrowModule k) (standardArrowModule_not_isZero k)
    (standardArrowModule_exists_summand k) X hX

end MO314570

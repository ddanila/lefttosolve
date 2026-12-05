import MO393635.BoundarySphere
import MO393635.Universe

open CategoryTheory

namespace AlgebraicSimplex

universe u

theorem exists_algebraic_spheres :
    ∃ (D : CosimplicialObject AlgebraicGeometry.Scheme.{u})
      (S : ℕ+ → AlgebraicGeometry.Scheme.{u}),
      ∀ n : ℕ+, Nonempty (ContinuousMap.HomotopyEquiv
        (SSet.toTop.obj (D.op ⋙ yoneda.obj (S n)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n : ℕ) + 1))) 1)) := by
  refine ⟨schemes.{u}, fun n => boundaryScheme.{u} ((n : ℕ) + 1), fun n => ?_⟩
  let k := (n : ℕ) + 1
  let e := (boundarySingularIso.{u} k).trans (boundaryTupleULiftIso.{u} k)
  let h := (SSet.toTop.mapIso e).trans (liftedRealizationIso.{u} (tupleSimplicialSet.{0} k))
  let h₀ : (SSet.toTop.obj (schemes.{u}.op ⋙
      yoneda.obj (boundaryScheme.{u} k))) ≃ₜ SSet.toTop.obj (tupleSimplicialSet.{0} k) :=
    (TopCat.homeoOfIso h).trans Homeomorph.ulift
  exact ⟨h₀.toHomotopyEquiv.trans ((vertexRealizationEquiv k).trans
    ((boundaryRealizationEquiv k).trans (boundarySphereHomeomorph (n : ℕ)).toHomotopyEquiv))⟩

end AlgebraicSimplex

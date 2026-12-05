import MO393635.Simplex
import MO393635.RealizedPrism

open CategoryTheory

namespace AlgebraicSimplex

noncomputable def vertexRealizationEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (tupleSimplicialSet.{0} n))
      (SSet.toTop.obj (vertexSimplicialSet n)) where
  toFun := (SSet.toTop.map (vertexSelection n)).hom
  invFun := (SSet.toTop.map (affineSection n)).hom
  left_inv := by
    have h := (realizeHomotopy (interpolationHomotopy n)).symm
    have hi := congrArg TopCat.Hom.hom (SSet.toTop.map_id (tupleSimplicialSet.{0} n))
    erw [hi] at h
    change Nonempty (((SSet.toTop.map (affineSection n)).hom.comp
      (SSet.toTop.map (vertexSelection n)).hom).Homotopy
       (TopCat.Hom.hom (𝟙 (SSet.toTop.obj (tupleSimplicialSet.{0} n)))))
    simpa only [Functor.map_comp, TopCat.hom_comp] using Nonempty.intro h
  right_inv := by
    have h := congrArg (fun f => (SSet.toTop.map f).hom) (affineSection_vertexSelection n)
    have hi := congrArg TopCat.Hom.hom (SSet.toTop.map_id (vertexSimplicialSet n))
    simp only [Functor.map_comp, TopCat.hom_comp] at h
    rw [h.trans hi]
    exact ⟨ContinuousMap.Homotopy.refl _⟩

end AlgebraicSimplex

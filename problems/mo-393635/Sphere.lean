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

/-- A point on the topological simplex boundary has a zero barycentric coordinate. -/
abbrev SimplexBoundary (n : ℕ) :=
  {w : stdSimplex ℝ (Fin (n + 1)) // ∃ i, w i = 0}

noncomputable def boundaryChart {m n : ℕ} (a : VertexTuple m n) :
    C(stdSimplex ℝ (Fin (m + 1)), SimplexBoundary n) where
  toFun w := ⟨stdSimplex.map a.val w, by
    obtain ⟨i, hi⟩ := a.property
    refine ⟨i, ?_⟩
    by_contra hn
    obtain ⟨j, hj, _⟩ := stdSimplex_map_nonzero a.val w hn
    exact hi j hj⟩
  continuous_toFun := (stdSimplex.continuous_map a.val).subtype_mk _

theorem boundaryChart_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : VertexTuple m n) (w : stdSimplex ℝ (Fin (l + 1))) :
    boundaryChart (VertexTuple.pullback f a) w = boundaryChart a (stdSimplex.map f w) := by
  apply Subtype.ext
  exact (stdSimplex.map_comp_apply f a.val w).symm

noncomputable def boundarySingularMap (n : ℕ) :
    vertexSimplicialSet n ⟶ TopCat.toSSet.obj (TopCat.of (SimplexBoundary n)) where
  app m := ↾fun a => (TopCat.toSSetObjEquiv (TopCat.of (SimplexBoundary n)) m).symm (boundaryChart a)
  naturality := by
    intro l m f
    ext : 2
    funext a
    let X := TopCat.of (SimplexBoundary n)
    change (X.toSSetObjEquiv m).symm (boundaryChart (VertexTuple.pullback f.unop.toOrderHom a)) =
      (TopCat.toSSet.obj X).map f.unop.op ((X.toSSetObjEquiv l).symm (boundaryChart a))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    exact boundaryChart_natural f.unop.toOrderHom a w

noncomputable def boundaryRealizationMap (n : ℕ) :
    SSet.toTop.obj (vertexSimplicialSet n) ⟶ TopCat.of (SimplexBoundary n) :=
  (sSetTopAdj.homEquiv _ _).symm (boundarySingularMap n)

theorem boundaryRealizationMap_chart {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (a : (vertexSimplicialSet n).obj m) (w : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    boundaryRealizationMap n (realizedChart a (ULift.up w)) = boundaryChart a w := by
  let X := TopCat.of (SimplexBoundary n)
  let F := boundaryRealizationMap n
  have he : sSetTopAdj.homEquiv _ _ F = boundarySingularMap n :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : vertexSimplicialSet n ⟶ TopCat.toSSet.obj X => η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app (vertexSimplicialSet n)).app m a).down ≫ F =
    ((X.toSSetObjEquiv m).symm (boundaryChart a)).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact ConcreteCategory.congr_hom hdown (ULift.up w)

theorem exists_increasing_boundaryChart {n : ℕ} (x : SimplexBoundary n) :
    ∃ (m : ℕ) (f : Fin (m + 1) →o Fin (n + 1)) (h : ∃ i, ∀ j, f j ≠ i)
      (w : stdSimplex ℝ (Fin (m + 1))), Function.Injective f ∧ (∀ j, w j ≠ 0) ∧
        boundaryChart (⟨f, h⟩ : VertexTuple m n) w = x := by
  let y : ChainSimplex (Fin (n + 1)) := ⟨x.val, fun i j _ _ => le_total i j⟩
  obtain ⟨m, f, w, hf, hw, he⟩ := exists_chainChart y
  have he' : stdSimplex.map f w = x.val := congrArg Subtype.val he
  obtain ⟨i, hi⟩ := x.property
  have h : ∀ j, f j ≠ i := by
    intro j hj
    have hn := stdSimplex_map_nonzero_at f w (hw j)
    rw [he', hj] at hn
    exact hn hi
  refine ⟨m, f, ⟨i, h⟩, w, hf, hw, ?_⟩
  exact Subtype.ext he'

theorem boundaryRealizationMap_surjective (n : ℕ) :
    Function.Surjective (boundaryRealizationMap n) := by
  intro x
  obtain ⟨m, f, h, w, _, _, he⟩ := exists_increasing_boundaryChart x
  let a : (vertexSimplicialSet n).obj (Opposite.op (SimplexCategory.mk m)) := ⟨f, h⟩
  exact ⟨realizedChart a (ULift.up w), (boundaryRealizationMap_chart a w).trans he⟩

end AlgebraicSimplex

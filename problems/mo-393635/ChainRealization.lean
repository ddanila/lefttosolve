import Mathlib

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

/-- Barycentric weights whose nonzero support is a chain in the vertex poset. -/
abbrev ChainSimplex (P : Type) [Preorder P] [Fintype P] :=
  {w : stdSimplex ℝ P // ∀ a b, w a ≠ 0 → w b ≠ 0 → a ≤ b ∨ b ≤ a}


def chainSSet (P : Type) [Preorder P] : SSet where
  obj m := Fin (m.unop.len + 1) →o P
  map f := ↾fun g => g.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem stdSimplex_map_nonzero {A P : Type} [Fintype A] [Fintype P]
    (f : A → P) (w : stdSimplex ℝ A) {a : P} (h : stdSimplex.map f w a ≠ 0) :
    ∃ i, f i = a ∧ w i ≠ 0 := by
  classical
  by_contra hn
  apply h
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have he : f i = a := by simpa using hi
  by_contra hw
  exact hn ⟨i, he, hw⟩

noncomputable def chainChart {P : Type} [PartialOrder P] [Fintype P]
    {m : ℕ} (f : Fin m →o P) : C(stdSimplex ℝ (Fin m), ChainSimplex P) where
  toFun w := ⟨stdSimplex.map f w, by
    intro a b ha hb
    obtain ⟨i, rfl, _⟩ := stdSimplex_map_nonzero f w ha
    obtain ⟨j, rfl, _⟩ := stdSimplex_map_nonzero f w hb
    exact (le_total i j).imp (fun h => f.monotone h) (fun h => f.monotone h)⟩
  continuous_toFun := (stdSimplex.continuous_map f).subtype_mk _

theorem chainChart_natural {P : Type} [PartialOrder P] [Fintype P]
    {m n : ℕ} (f : Fin m →o Fin n) (g : Fin n →o P) (w : stdSimplex ℝ (Fin m)) :
    chainChart (g.comp f) w = chainChart g (stdSimplex.map f w) := by
  apply Subtype.ext
  exact (stdSimplex.map_comp_apply f g w).symm

noncomputable def chainSingularMap (P : Type) [PartialOrder P] [Fintype P] :
    chainSSet P ⟶ TopCat.toSSet.obj (TopCat.of (ChainSimplex P)) where
  app m := ↾fun f => ((TopCat.of (ChainSimplex P)).toSSetObjEquiv m).symm (chainChart f)
  naturality := by
    intro l m f
    ext : 2
    funext g
    change ((TopCat.of (ChainSimplex P)).toSSetObjEquiv m).symm
      (chainChart (g.comp f.unop.toOrderHom)) =
      (TopCat.toSSet.obj (TopCat.of (ChainSimplex P))).map f.unop.op
        (((TopCat.of (ChainSimplex P)).toSSetObjEquiv l).symm (chainChart g))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    exact chainChart_natural f.unop.toOrderHom g w

noncomputable def chainRealizationMap (P : Type) [PartialOrder P] [Fintype P] :
    SSet.toTop.obj (chainSSet P) ⟶ TopCat.of (ChainSimplex P) :=
  (sSetTopAdj.homEquiv _ _).symm (chainSingularMap P)

end AlgebraicSimplex

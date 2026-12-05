import MO393635.ChainRealization
import MO393635.Prism

open CategoryTheory
open scoped MonoidalCategory Simplicial

namespace AlgebraicSimplex

/-- A simplex of the product is a monotone string of pairs of vertices. -/
def prismChainEquiv (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    ((SSet.stdSimplex.obj n ⊗ Δ[1] : SSet).obj m) ≃
      (Fin (m.unop.len + 1) →o (Fin (n.len + 1) × Fin 2)) where
  toFun x := ⟨fun i => ((SSet.stdSimplex.objEquiv x.1).toOrderHom i,
      (SSet.stdSimplex.objEquiv x.2).toOrderHom i),
    fun _ _ h => ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
      (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩⟩
  invFun x :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (x i).1, fun _ _ h => (x.monotone h).1⟩),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (x i).2, fun _ _ h => (x.monotone h).2⟩))
  left_inv x := by
    apply Prod.ext
    · apply SSet.stdSimplex.objEquiv.injective
      simp only [Equiv.apply_symm_apply]
      ext i : 3
      rfl
    · apply SSet.stdSimplex.objEquiv.injective
      simp only [Equiv.apply_symm_apply]
      ext i : 3
      rfl
  right_inv x := by
    apply OrderHom.ext
    funext i
    rfl

def prismChainIso (n : SimplexCategory) :
    SSet.stdSimplex.obj n ⊗ Δ[1] ≅ chainSSet (Fin (n.len + 1) × Fin 2) :=
  NatIso.ofComponents (fun m => (prismChainEquiv n m).toIso) (by
    intro l m f
    ext : 2
    funext a
    change prismChainEquiv n m
      (((SSet.stdSimplex.obj n).map f a.1), ((Δ[1] : SSet).map f a.2)) =
      (prismChainEquiv n l a).comp f.unop.toOrderHom
    rw [SSet.stdSimplex.map_apply, SSet.stdSimplex.map_apply]
    apply OrderHom.ext
    funext i
    rfl)

noncomputable def standardPrismMap (n : SimplexCategory) :
    C(stdSimplex ℝ (Fin (n.len + 1)) × unitInterval,
      SSet.toTop.obj (SSet.stdSimplex.obj n ⊗ Δ[1])) where
  toFun x := SSet.toTop.map (prismChainIso n).inv
    ((chainRealizationHomeomorph _).symm
      ⟨Prism.prismWeights (x.1, unitInterval.symm x.2),
        fun _ _ => Prism.prismWeight_chain x.1.property.1⟩)
  continuous_toFun := by
    apply (SSet.toTop.map (prismChainIso n).inv).hom.continuous.comp
    apply (chainRealizationHomeomorph _).symm.continuous.comp
    apply Continuous.subtype_mk
    exact (Prism.continuous_prismWeights _).comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))

theorem prismWeights_endpoint {n : ℕ} (w : stdSimplex ℝ (Fin n)) (k : Fin 2) (i : Fin n)
    (j : Fin 2) :
    Prism.prismWeight w.val (1 - (k.val : ℝ)) (i, j) = if j = k then w i else 0 := by
  let a := Prism.cumulativeWeight (Prism.extendWeights w.val) i.val
  let b := Prism.cumulativeWeight (Prism.extendWeights w.val) (i.val + 1)
  have hmono := Prism.cumulativeWeight_mono (Prism.extendWeights_nonneg w.property.1)
  have ha₀ : 0 ≤ a := by
    simpa [a, Prism.cumulativeWeight] using hmono (Nat.zero_le i.val)
  have hab : a ≤ b := hmono (Nat.le_succ i.val)
  have hb₁ : b ≤ 1 := by
    simpa [Prism.cumulativeWeight_extendWeights, w.property.2] using hmono i.isLt
  have hw : b - a = w.val i := by
    simp [a, b, Prism.cumulativeWeight, Finset.sum_range_succ, Prism.extendWeights, i.isLt]
  change (if j = 0 then Prism.lower (1 - (k.val : ℝ)) a b
    else Prism.upper (1 - (k.val : ℝ)) a b) = if j = k then w.val i else 0
  fin_cases k <;> fin_cases j <;>
    simp [Prism.lower, Prism.upper,
      min_eq_right (hab.trans hb₁), min_eq_right hb₁,
      max_eq_left (hab.trans hb₁), max_eq_left hb₁, min_eq_left ha₀,
      min_eq_left (ha₀.trans hab), max_eq_right ha₀, max_eq_right (ha₀.trans hab), hw]

end AlgebraicSimplex

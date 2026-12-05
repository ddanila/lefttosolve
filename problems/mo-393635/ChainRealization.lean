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

noncomputable def realizedChart {S : SSet} {m : SimplexCategoryᵒᵖ} (a : S.obj m) :
    SimplexCategory.toTop.obj m.unop ⟶ SSet.toTop.obj S :=
  SSet.toTopSimplex.inv.app _ ≫ SSet.toTop.map (SSet.yonedaEquiv.symm a)

theorem chainRealizationMap_chart {P : Type} [PartialOrder P] [Fintype P]
    {m : SimplexCategoryᵒᵖ} (a : (chainSSet P).obj m)
    (w : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    chainRealizationMap P (realizedChart a (ULift.up w)) = chainChart a w := by
  let F := chainRealizationMap P
  have he : sSetTopAdj.homEquiv _ _ F = chainSingularMap P :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : chainSSet P ⟶ TopCat.toSSet.obj (TopCat.of (ChainSimplex P)) =>
    η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app (chainSSet P)).app m a).down ≫ F =
    (((TopCat.of (ChainSimplex P)).toSSetObjEquiv m).symm (chainChart a)).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact ConcreteCategory.congr_hom hdown (ULift.up w)

theorem exists_chainChart {P : Type} [PartialOrder P] [Fintype P]
    (x : ChainSimplex P) : ∃ (m : ℕ) (f : Fin (m + 1) →o P)
      (w : stdSimplex ℝ (Fin (m + 1))), Function.Injective f ∧ chainChart f w = x := by
  classical
  let A := {i : P // x.val i ≠ 0}
  let : LinearOrder A := Relation.linearOrderOfSymmGen fun a b => x.property a b a.property b.property
  have hn : Nonempty A := by
    by_contra h
    have hz (i : P) : x.val i = 0 := by
      by_contra hi
      exact h ⟨⟨i, hi⟩⟩
    have hs : ∑ i : P, x.val i = 1 := x.val.property.2
    simp [hz] at hs
  let m := Fintype.card A - 1
  have hm : Fintype.card A = m + 1 := by
    have hp := Fintype.card_pos_iff.mpr hn
    dsimp [m]
    omega
  let e := Fintype.orderIsoFinOfCardEq A hm
  let f : Fin (m + 1) →o P := ⟨fun i => (e i).val, fun _ _ h => e.monotone h⟩
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let w : stdSimplex ℝ (Fin (m + 1)) := ⟨fun i => x.val (f i), fun i => x.val.property.1 (f i), by
    change ∑ i, x.val (e i).val = 1
    refine (e.toEquiv.sum_comp (fun i : A => x.val i.val)).trans ?_
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : P => x.val i ≠ 0))
      (fun i => by simp) (fun i : P => x.val i)]
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) x.val.property.2
    intro i _
    change (if x.val i ≠ 0 then x.val i else 0) = x.val i
    by_cases h : x.val i = 0 <;> simp [h]⟩
  refine ⟨m, f, w, hf, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change stdSimplex.map f w a = x.val a
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases ha : x.val a = 0
  · rw [ha]
    apply Finset.sum_eq_zero
    intro i hi
    have he : f i = a := by simpa using hi
    change x.val (f i) = 0
    rw [he, ha]
  · let i := e.symm ⟨a, ha⟩
    have he : f i = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
    rw [Finset.sum_eq_single i]
    · change x.val (f i) = x.val a
      rw [he]
    · intro j hj hji
      have hja : f j = a := by simpa using hj
      exact (hji (hf (hja.trans he.symm))).elim
    · simp [he]

theorem chainRealizationMap_surjective (P : Type) [PartialOrder P] [Fintype P] :
    Function.Surjective (chainRealizationMap P) := by
  intro x
  obtain ⟨m, f, w, _, hx⟩ := exists_chainChart x
  refine ⟨realizedChart (m := Opposite.op (SimplexCategory.mk m)) f (ULift.up w), ?_⟩
  exact (chainRealizationMap_chart (m := Opposite.op (SimplexCategory.mk m)) f w).trans hx

open CategoryTheory.Limits

theorem realizedChart_cover {S : SSet.{0}} (x : SSet.toTop.obj S) :
    ∃ (m : SimplexCategoryᵒᵖ) (a : S.obj m) (w : SimplexCategory.toTop.obj m.unop),
      realizedChart a w = x := by
  let : Category (CostructuredArrow SSet.stdSimplex.{0} S) :=
    CategoryTheory.instCategoryCostructuredArrow_1 SSet.stdSimplex S
  let c := (Functor.LeftExtension.mk SSet.toTop.{0} SSet.toTopSimplex.inv).coconeAt S
  have hc : IsColimit c :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension SSet.toTop SSet.toTopSimplex.inv S
  let U := forget TopCat.{0}
  have hu : IsColimit (U.mapCocone c) := isColimitOfPreserves U hc
  obtain ⟨j, w, hw⟩ := Types.jointly_surjective_of_isColimit hu x
  change (SSet.toTopSimplex.inv.app j.left ≫ SSet.toTop.map j.hom) w = x at hw
  exact ⟨Opposite.op j.left, SSet.yonedaEquiv j.hom, w, by
    simpa [realizedChart] using hw⟩

theorem realizedChart_comp {S : SSet} {l m : SimplexCategory}
    (f : l ⟶ m) (a : S.obj (Opposite.op m)) (w : SimplexCategory.toTop.obj l) :
    realizedChart (S.map f.op a) w =
      realizedChart a (SimplexCategory.toTop.map f w) := by
  have he : SSet.yonedaEquiv.symm (S.map f.op a) =
      SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm a := by
    exact (SSet.yonedaEquiv_symm_naturality_left f a).symm
  unfold realizedChart
  simp only [he, Functor.map_comp]
  exact ConcreteCategory.congr_hom (SSet.toTopSimplex.inv.naturality_assoc f _).symm w

end AlgebraicSimplex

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

theorem stdSimplex_map_nonzero_at {A P : Type} [Fintype A] [Fintype P]
    (f : A → P) (w : stdSimplex ℝ A) {i : A} (h : w i ≠ 0) :
    stdSimplex.map f w (f i) ≠ 0 := by
  classical
  have hp : 0 < w i := lt_of_le_of_ne (w.property.1 i) (Ne.symm h)
  apply ne_of_gt
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact hp.trans_le (Finset.single_le_sum (fun j _ => w.property.1 j) (by simp))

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
      (w : stdSimplex ℝ (Fin (m + 1))), Function.Injective f ∧ (∀ i, w i ≠ 0) ∧ chainChart f w = x := by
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
  refine ⟨m, f, w, hf, fun i => (e i).property, ?_⟩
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
  obtain ⟨m, f, w, _, _, hx⟩ := exists_chainChart x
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

theorem realizedChainChart_reduce {P : Type} [PartialOrder P] [Fintype P]
    {m : ℕ} (a : (chainSSet P).obj (Opposite.op (SimplexCategory.mk m)))
    (w : stdSimplex ℝ (Fin (m + 1))) :
    ∃ (l : ℕ) (b : (chainSSet P).obj (Opposite.op (SimplexCategory.mk l)))
      (v : stdSimplex ℝ (Fin (l + 1))), (∀ i, v i ≠ 0) ∧
        realizedChart b (ULift.up v) = realizedChart a (ULift.up w) := by
  let x : ChainSimplex (Fin (m + 1)) := ⟨w, fun i j _ _ => le_total i j⟩
  obtain ⟨l, f, v, _, hv, he⟩ := exists_chainChart x
  let u := SimplexCategory.mkHom f
  refine ⟨l, (chainSSet P).map u.op a, v, hv, ?_⟩
  refine (realizedChart_comp u a (ULift.up v)).trans ?_
  have hw : stdSimplex.map f v = w := congrArg Subtype.val he
  exact congrArg (fun z : stdSimplex ℝ (Fin (m + 1)) => realizedChart a (ULift.up z)) hw

theorem realizedChainChart_eq_of_weights {P : Type} [PartialOrder P] [Fintype P]
    {m n : ℕ} (a : Fin (m + 1) →o P) (b : Fin (n + 1) →o P)
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (n + 1)))
    (hw : ∀ i, w i ≠ 0) (hb : Function.Injective b)
    (he : chainChart a w = chainChart b v) :
    realizedChart (m := Opposite.op (SimplexCategory.mk m)) (S := chainSSet P) a (ULift.up w) =
      realizedChart (m := Opposite.op (SimplexCategory.mk n)) (S := chainSSet P) b (ULift.up v) := by
  classical
  have hmap : stdSimplex.map a w = stdSimplex.map b v := congrArg Subtype.val he
  have hfactor (i : Fin (m + 1)) : ∃ j, b j = a i := by
    have h := stdSimplex_map_nonzero_at a w (hw i)
    rw [hmap] at h
    obtain ⟨j, hj, _⟩ := stdSimplex_map_nonzero b v h
    exact ⟨j, hj⟩
  choose q hq using hfactor
  let f : Fin (m + 1) →o Fin (n + 1) := ⟨q, by
    intro i j hij
    by_contra hn
    have hlt : q j < q i := lt_of_not_ge hn
    have hle : b (q j) ≤ b (q i) := b.monotone hlt.le
    have har : b (q i) ≤ b (q j) := by
      rw [hq, hq]
      exact a.monotone hij
    exact hlt.ne (hb (le_antisymm hle har))⟩
  have hbf : b ∘ f = a := funext hq
  have hpush : stdSimplex.map f w = v := by
    have hs : stdSimplex.map b (stdSimplex.map f w) = stdSimplex.map b v := by
      rw [stdSimplex.map_comp_apply, hbf, hmap]
    let r := Function.invFun b
    have hr : r ∘ b = id := funext (Function.leftInverse_invFun hb)
    have hback (z : stdSimplex ℝ (Fin (n + 1))) :
        stdSimplex.map r (stdSimplex.map b z) = z := by
      rw [stdSimplex.map_comp_apply, hr, stdSimplex.map_id_apply]
    have h := congrArg (stdSimplex.map r) hs
    simpa only [hback] using h
  let u := SimplexCategory.mkHom f
  have ha : (chainSSet P).map u.op b = a := by
    change b.comp f = a
    exact OrderHom.ext _ _ (funext hq)
  refine (congrArg (fun c : (chainSSet P).obj (Opposite.op (SimplexCategory.mk m)) =>
      realizedChart c (ULift.up w)) ha.symm).trans ?_
  refine (realizedChart_comp (S := chainSSet P) u b (ULift.up w)).trans ?_
  exact congrArg (fun z : stdSimplex ℝ (Fin (n + 1)) => realizedChart (m := Opposite.op (SimplexCategory.mk n)) (S := chainSSet P) b (ULift.up z)) hpush

theorem chainRealizationMap_injective (P : Type) [PartialOrder P] [Fintype P] :
    Function.Injective (chainRealizationMap P) := by
  intro x y he
  obtain ⟨n, b, v, hb, _, hc⟩ := exists_chainChart (chainRealizationMap P x)
  have canonical (z : SSet.toTop.obj (chainSSet P))
      (hz : chainRealizationMap P z = chainRealizationMap P x) :
      z = realizedChart (m := Opposite.op (SimplexCategory.mk n)) (S := chainSSet P) b (ULift.up v) := by
    obtain ⟨m, a, w, h⟩ := realizedChart_cover z
    obtain ⟨l, c, u, hu, heq⟩ := realizedChainChart_reduce (m := m.unop.len) a w.down
    have hc' : chainChart c u = chainChart b v := calc
      _ = chainRealizationMap P (realizedChart c (ULift.up u)) :=
        (chainRealizationMap_chart c u).symm
      _ = chainRealizationMap P z := congrArg (chainRealizationMap P) (heq.trans h)
      _ = chainRealizationMap P x := hz
      _ = _ := hc.symm
    exact (heq.trans h).symm.trans (realizedChainChart_eq_of_weights c b u v hu hb hc')
  exact (canonical x rfl).trans (canonical y he.symm).symm

theorem chainRealization_compact (P : Type) [PartialOrder P] [Fintype P] :
    CompactSpace (SSet.toTop.obj (chainSSet P)) := by
  let I := Σ n : Fin (Fintype.card P), Fin (n.val + 1) →o P
  let : Finite I := by
    change Finite (Σ n : Fin (Fintype.card P), Fin (n.val + 1) →o P)
    let (n : Fin (Fintype.card P)) : Finite (Fin (n.val + 1) →o P) :=
      Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  let chart (i : I) (w : stdSimplex ℝ (Fin (i.1.val + 1))) :
      SSet.toTop.obj (chainSSet P) :=
    realizedChart (m := Opposite.op (SimplexCategory.mk i.1.val)) (S := chainSSet P) i.2 (ULift.up w)
  have hc : IsCompact (⋃ i : I, Set.range (chart i)) := by
    apply isCompact_iUnion
    intro i
    have hcont : Continuous (chart i) :=
      (realizedChart (m := Opposite.op (SimplexCategory.mk i.1.val))
        (S := chainSSet P) i.2).hom.continuous.comp Homeomorph.ulift.symm.continuous
    have hc' : CompactSpace (stdSimplex ℝ (Fin (i.1.val + 1))) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
    exact @isCompact_range _ _ _ _ hc' (chart i) hcont
  have he : (⋃ i : I, Set.range (chart i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, f, w, hf, _, hw⟩ := exists_chainChart (chainRealizationMap P x)
    have hn : n < Fintype.card P := by
      have hh := Fintype.card_le_of_injective f hf
      simpa using hh
    refine Set.mem_iUnion.mpr ⟨⟨⟨n, hn⟩, f⟩, w, ?_⟩
    apply chainRealizationMap_injective P
    exact (chainRealizationMap_chart (m := Opposite.op (SimplexCategory.mk n)) f w).trans hw
  exact ⟨he ▸ hc⟩

noncomputable def chainRealizationHomeomorph (P : Type) [PartialOrder P] [Fintype P] :
    (SSet.toTop.obj (chainSSet P)) ≃ₜ ChainSimplex P := by
  letI := chainRealization_compact P
  exact (Equiv.ofBijective (chainRealizationMap P)
    ⟨chainRealizationMap_injective P, chainRealizationMap_surjective P⟩).toHomeomorphOfContinuousClosed
      (chainRealizationMap P).hom.continuous
      (fun s hs => (hs.isCompact.image (chainRealizationMap P).hom.continuous).isClosed)

theorem realizedChart_postcomp {S T : SSet} (g : S ⟶ T) {m : SimplexCategoryᵒᵖ}
    (a : S.obj m) (w : SimplexCategory.toTop.obj m.unop) :
    realizedChart (g.app m a) w = SSet.toTop.map g (realizedChart a w) := by
  have he : SSet.yonedaEquiv.symm (g.app m a) = SSet.yonedaEquiv.symm a ≫ g :=
    (SSet.yonedaEquiv_symm_comp a g).symm
  simp [realizedChart, he, Functor.map_comp]

def chainMap {P Q : Type} [Preorder P] [Preorder Q] (f : P →o Q) :
    chainSSet P ⟶ chainSSet Q where
  app _ := ↾fun a => f.comp a
  naturality := by
    intro l m g
    ext : 2
    funext a
    rfl

set_option maxHeartbeats 800000 in
theorem chainRealizationMap_map {P Q : Type} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (f : P →o Q) (z : SSet.toTop.obj (chainSSet P)) :
    (chainRealizationMap Q (SSet.toTop.map (chainMap f) z)).val =
      stdSimplex.map f (chainRealizationMap P z).val := by
  obtain ⟨m, a, w, rfl⟩ := realizedChart_cover z
  have hp := realizedChart_postcomp (chainMap f) a w
  have hq := chainRealizationMap_chart ((chainMap f).app m a) w.down
  have hs := chainRealizationMap_chart a w.down
  change (chainRealizationMap Q (SSet.toTop.map (chainMap f) (realizedChart a w))).val =
    stdSimplex.map f (chainRealizationMap P (realizedChart a w)).val
  erw [← hp, hq, hs]
  exact (stdSimplex.map_comp_apply (show Fin (m.unop.len + 1) →o P from a) f w.down).symm

end AlgebraicSimplex

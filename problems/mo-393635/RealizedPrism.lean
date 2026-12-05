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

def prismVertexMap {l m : SimplexCategory} (f : l ⟶ m) :
    (Fin (l.len + 1) × Fin 2) →o (Fin (m.len + 1) × Fin 2) :=
  ⟨fun p => (f.toOrderHom p.1, p.2), fun _ _ h => ⟨f.toOrderHom.monotone h.1, h.2⟩⟩

theorem prismChainIso_natural {l m : SimplexCategory} (f : l ⟶ m) :
    (SSet.stdSimplex.map f ▷ Δ[1]) ≫ (prismChainIso m).hom =
      (prismChainIso l).hom ≫ chainMap (prismVertexMap f) := by
  apply NatTrans.ext
  funext k
  ext : 2
  funext x
  change prismChainEquiv m k (((SSet.stdSimplex.map f).app k x.1), x.2) =
    (prismVertexMap f).comp (prismChainEquiv l k x)
  obtain ⟨a, ha⟩ := SSet.stdSimplex.objEquiv.symm.surjective x.1
  rw [← ha, ← SSet.stdSimplex.objEquiv_symm_comp]
  apply OrderHom.ext
  funext i
  change ((SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (a ≫ f))).toOrderHom i,
    (SSet.stdSimplex.objEquiv x.2).toOrderHom i) =
    (f.toOrderHom ((SSet.stdSimplex.objEquiv x.1).toOrderHom i),
      (SSet.stdSimplex.objEquiv x.2).toOrderHom i)
  rw [← ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

noncomputable def standardPrismCoordinates (n : SimplexCategory) :
    SSet.toTop.obj (SSet.stdSimplex.obj n ⊗ Δ[1]) → ChainSimplex (Fin (n.len + 1) × Fin 2) :=
  fun x => chainRealizationMap _ (SSet.toTop.map (prismChainIso n).hom x)

theorem standardPrismCoordinates_injective (n : SimplexCategory) :
    Function.Injective (standardPrismCoordinates n) := by
  intro x y h
  have he := chainRealizationMap_injective _ h
  have h' := congrArg (fun w => SSet.toTop.map (prismChainIso n).inv w) he
  simpa [← TopCat.comp_app, ← Functor.map_comp] using h'

theorem standardPrismCoordinates_map (n : SimplexCategory)
    (x : stdSimplex ℝ (Fin (n.len + 1)) × unitInterval) :
    (standardPrismCoordinates n (standardPrismMap n x)).val =
      Prism.prismWeights (x.1, unitInterval.symm x.2) := by
  change (chainRealizationHomeomorph _ (SSet.toTop.map (prismChainIso n).hom
    (SSet.toTop.map (prismChainIso n).inv
      ((chainRealizationHomeomorph _).symm _)))).val = _
  rw [← TopCat.comp_app, ← Functor.map_comp, Iso.inv_hom_id]
  erw [SSet.toTop.map_id]
  exact
    congrArg Subtype.val ((chainRealizationHomeomorph _).apply_symm_apply
      ⟨Prism.prismWeights (x.1, unitInterval.symm x.2),
        fun _ _ => Prism.prismWeight_chain x.1.property.1⟩)

theorem prismWeights_push {l m : SimplexCategory} (f : l ⟶ m)
    (w : stdSimplex ℝ (Fin (l.len + 1))) (t : unitInterval) :
    stdSimplex.map (prismVertexMap f) (Prism.prismWeights (w, t)) =
      Prism.prismWeights (stdSimplex.map f.toOrderHom w, t) := by
  classical
  have hmap : (stdSimplex.map f.toOrderHom w).val = Prism.pushWeights f.toOrderHom w.val := by
    funext i
    change stdSimplex.map f.toOrderHom w i = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rfl
  apply Subtype.ext
  funext p
  change stdSimplex.map (prismVertexMap f) (Prism.prismWeights (w, t)) p =
    Prism.prismWeight (stdSimplex.map f.toOrderHom w).val t.val p
  rw [hmap]
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hrow (i : Fin (l.len + 1)) :
      (∑ j : Fin 2, if prismVertexMap f (i, j) = p then Prism.prismWeight w.val t.val (i, j) else 0) =
        if f.toOrderHom i = p.1 then Prism.prismWeight w.val t.val (i, p.2) else 0 := by
    change (∑ j : Fin 2, if (f.toOrderHom i, j) = p then
      Prism.prismWeight w.val t.val (i, j) else 0) = _
    simp only [Prod.ext_iff]
    by_cases h : f.toOrderHom i = p.1 <;> simp [h]
  change (∑ i, ∑ j : Fin 2, if prismVertexMap f (i, j) = p then
    Prism.prismWeight w.val t.val (i, j) else 0) = _
  simp only [hrow]
  exact Prism.pushWeights_prismWeight f.toOrderHom.monotone w t p.1 p.2

theorem standardPrismCoordinates_natural {l m : SimplexCategory} (f : l ⟶ m)
    (z : SSet.toTop.obj (SSet.stdSimplex.obj l ⊗ Δ[1])) :
    (standardPrismCoordinates m (SSet.toTop.map (SSet.stdSimplex.map f ▷ Δ[1]) z)).val =
      stdSimplex.map (prismVertexMap f) (standardPrismCoordinates l z).val := by
  unfold standardPrismCoordinates
  have h := ConcreteCategory.congr_hom
    (congrArg (fun g => SSet.toTop.map g) (prismChainIso_natural f)) z
  simp only [Functor.map_comp, TopCat.comp_app] at h
  erw [h]
  exact chainRealizationMap_map (prismVertexMap f) (SSet.toTop.map (prismChainIso l).hom z)

theorem standardPrismMap_natural {l m : SimplexCategory} (f : l ⟶ m)
    (w : stdSimplex ℝ (Fin (l.len + 1))) (t : unitInterval) :
    SSet.toTop.map (SSet.stdSimplex.map f ▷ Δ[1]) (standardPrismMap l (w, t)) =
      standardPrismMap m (stdSimplex.map f.toOrderHom w, t) := by
  apply standardPrismCoordinates_injective m
  apply Subtype.ext
  rw [standardPrismCoordinates_natural, standardPrismCoordinates_map, standardPrismCoordinates_map]
  exact prismWeights_push f w (unitInterval.symm t)

noncomputable def standardPrismEndpoint (n : SimplexCategory) (k : Fin 2) :
    SSet.stdSimplex.obj n ⟶ SSet.stdSimplex.obj n ⊗ Δ[1] :=
  if k = 0 then SSet.ι₀ else SSet.ι₁

def prismEndpointVertices (n : SimplexCategory) (k : Fin 2) :
    Fin (n.len + 1) →o (Fin (n.len + 1) × Fin 2) :=
  ⟨fun i => (i, k), fun _ _ h => ⟨h, le_rfl⟩⟩

theorem standardPrismEndpoint_chart (n : ℕ) (k : Fin 2) :
    (SSet.yonedaEquiv ((standardPrismEndpoint (SimplexCategory.mk n) k) ≫
      (prismChainIso (SimplexCategory.mk n)).hom)) =
      prismEndpointVertices (SimplexCategory.mk n) k := by
  change prismChainEquiv (SimplexCategory.mk n) _
    ((standardPrismEndpoint (SimplexCategory.mk n) k).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk n)))) = _
  apply OrderHom.ext
  funext i
  fin_cases k
  · change ((SSet.stdSimplex.objEquiv ((SSet.ι₀.app _ _).1)).toOrderHom i,
      (SSet.stdSimplex.objEquiv ((SSet.ι₀.app _ _).2)).toOrderHom i) = (i, 0)
    rfl
  · change ((SSet.stdSimplex.objEquiv ((SSet.ι₁.app _ _).1)).toOrderHom i,
      (SSet.stdSimplex.objEquiv ((SSet.ι₁.app _ _).2)).toOrderHom i) = (i, 1)
    rfl

theorem standardPrismMap_endpoint (n : ℕ) (k : Fin 2) (w : stdSimplex ℝ (Fin (n + 1))) :
    standardPrismMap (SimplexCategory.mk n) (w, ⟨k.val, by exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.isLt⟩⟩) =
      SSet.toTop.map (standardPrismEndpoint (SimplexCategory.mk n) k)
        (SSet.toTopSimplex.inv.app (SimplexCategory.mk n) (ULift.up w)) := by
  apply standardPrismCoordinates_injective
  apply Subtype.ext
  rw [standardPrismCoordinates_map]
  let g := standardPrismEndpoint (SimplexCategory.mk n) k ≫
    (prismChainIso (SimplexCategory.mk n)).hom
  have he : realizedChart (SSet.yonedaEquiv g) (ULift.up w) =
      SSet.toTop.map g (SSet.toTopSimplex.inv.app (SimplexCategory.mk n) (ULift.up w)) := by
    simp [realizedChart, Function.comp_def]
  have h := chainRealizationMap_chart (SSet.yonedaEquiv g) w
  rw [he] at h
  have hc : (standardPrismCoordinates (SimplexCategory.mk n)
      (SSet.toTop.map (standardPrismEndpoint (SimplexCategory.mk n) k)
        (SSet.toTopSimplex.inv.app (SimplexCategory.mk n) (ULift.up w)))).val =
        stdSimplex.map (prismEndpointVertices (SimplexCategory.mk n) k) w := by
    have hh := congrArg Subtype.val h
    change _ = (chainChart (SSet.yonedaEquiv g) w).val at hh
    erw [standardPrismEndpoint_chart n k] at hh
    unfold standardPrismCoordinates
    simp only [g, Functor.map_comp, TopCat.comp_app] at hh
    exact hh
  rw [hc]
  apply Subtype.ext
  funext p
  change Prism.prismWeight w.val (1 - (k.val : ℝ)) p =
    stdSimplex.map (prismEndpointVertices (SimplexCategory.mk n) k) w p
  rw [prismWeights_endpoint w k p.1 p.2, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  classical
  change (if p.2 = k then w p.1 else 0) =
    ∑ i : Fin (n + 1), if (i, k) = p then w i else 0
  by_cases hk : p.2 = k
  · symm
    rw [if_pos hk, Finset.sum_eq_single p.1]
    · simp [Prod.ext_iff, hk]
    · intro i _ hi
      simp [Prod.ext_iff, hi]
    · simp
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro i _
    simp [Prod.ext_iff, Ne.symm hk]

noncomputable def prismChart {S : SSet} {m : SimplexCategoryᵒᵖ} (a : S.obj m) :
    C(stdSimplex ℝ (Fin (m.unop.len + 1)) × unitInterval, SSet.toTop.obj (S ⊗ Δ[1])) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm a ▷ Δ[1])).hom.comp (standardPrismMap m.unop)

theorem prismChart_natural {S : SSet} {l m : SimplexCategoryᵒᵖ} (f : l ⟶ m)
    (a : S.obj l) (w : stdSimplex ℝ (Fin (m.unop.len + 1))) (t : unitInterval) :
    prismChart (S.map f a) (w, t) = prismChart a (stdSimplex.map f.unop.toOrderHom w, t) := by
  have he : SSet.yonedaEquiv.symm (S.map f a) =
      SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm a :=
    (SSet.yonedaEquiv_symm_naturality_left f.unop a).symm
  unfold prismChart
  simp only [ContinuousMap.comp_apply, he, MonoidalCategory.comp_whiskerRight, Functor.map_comp,
    TopCat.hom_comp, ContinuousMap.comp_apply]
  exact congrArg (fun z => SSet.toTop.map (SSet.yonedaEquiv.symm a ▷ Δ[1]) z)
    (standardPrismMap_natural f.unop w t)

noncomputable def prismPathSingularMap (S : SSet) :
    S ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1]))) where
  app m := ↾fun a => (TopCat.toSSetObjEquiv _ m).symm (prismChart a).curry
  naturality := by
    intro l m f
    ext : 2
    funext a
    let X := TopCat.of C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1]))
    change (TopCat.toSSetObjEquiv X m).symm (prismChart (S.map f a)).curry =
      (TopCat.toSSet.obj X).map f.unop.op ((TopCat.toSSetObjEquiv X l).symm (prismChart a).curry)
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    apply ContinuousMap.ext
    intro t
    exact prismChart_natural f a w t

noncomputable def realizationPrism (S : SSet) :
    C((SSet.toTop.obj S) × unitInterval, SSet.toTop.obj (S ⊗ Δ[1])) :=
  ((sSetTopAdj.homEquiv _ _).symm (prismPathSingularMap S)).hom.uncurry

theorem realizationPrism_chart {S : SSet} {m : SimplexCategoryᵒᵖ} (a : S.obj m)
    (w : stdSimplex ℝ (Fin (m.unop.len + 1))) (t : unitInterval) :
    realizationPrism S (realizedChart a (ULift.up w), t) = prismChart a (w, t) := by
  let F := (sSetTopAdj.homEquiv _ _).symm (prismPathSingularMap S)
  have he : sSetTopAdj.homEquiv _ _ F = prismPathSingularMap S :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : S ⟶ TopCat.toSSet.obj
    (TopCat.of C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1]))) => η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app S).app m a).down ≫ F =
    ((TopCat.toSSetObjEquiv _ m).symm (prismChart a).curry).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact congrArg (fun g : C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1])) => g t)
    (ConcreteCategory.congr_hom hdown (ULift.up w))

noncomputable def prismEndpoint (S : SSet) (k : Fin 2) : S ⟶ S ⊗ Δ[1] :=
  if k = 0 then SSet.ι₀ else SSet.ι₁

def prismEndpointTime (k : Fin 2) : unitInterval :=
  ⟨k.val, Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

theorem prismEndpoint_natural {S T : SSet} (g : S ⟶ T) (k : Fin 2) :
    prismEndpoint S k ≫ g ▷ Δ[1] = g ≫ prismEndpoint T k := by
  by_cases hk : k = 0 <;> simp [prismEndpoint, hk]

theorem realizationPrism_endpoint (S : SSet) (k : Fin 2) (z : SSet.toTop.obj S) :
    realizationPrism S (z, prismEndpointTime k) = SSet.toTop.map (prismEndpoint S k) z := by
  obtain ⟨m, a, w, rfl⟩ := realizedChart_cover z
  have he := realizationPrism_chart a w.down (prismEndpointTime k)
  change realizationPrism S (realizedChart a w, prismEndpointTime k) = _ at he
  rw [he]
  have h := standardPrismMap_endpoint m.unop.len k w.down
  change standardPrismMap m.unop (w.down, prismEndpointTime k) =
    SSet.toTop.map (prismEndpoint (SSet.stdSimplex.obj m.unop) k)
      (SSet.toTopSimplex.inv.app m.unop w) at h
  unfold prismChart realizedChart
  simp only [ContinuousMap.comp_apply]
  erw [h]
  have hn := ConcreteCategory.congr_hom (congrArg (fun g => SSet.toTop.map g)
    (prismEndpoint_natural (SSet.yonedaEquiv.symm a) k)) (SSet.toTopSimplex.inv.app m.unop w)
  simpa only [Functor.map_comp, TopCat.comp_app] using hn

noncomputable def realizeHomotopy {S T : SSet} {f g : S ⟶ T} (H : SSet.Homotopy f g) :
    ContinuousMap.Homotopy (SSet.toTop.map f).hom (SSet.toTop.map g).hom where
  toContinuousMap := (SSet.toTop.map H.h).hom.comp
    ((realizationPrism S).comp ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩)
  map_zero_left z := by
    change SSet.toTop.map H.h (realizationPrism S (z, 0)) = SSet.toTop.map f z
    have ht : prismEndpointTime 0 = 0 := by
      apply Subtype.ext
      norm_num [prismEndpointTime]
    rw [← ht, realizationPrism_endpoint]
    erw [← TopCat.comp_app, ← SSet.toTop.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun f => SSet.toTop.map f) H.h₀) z
  map_one_left z := by
    change SSet.toTop.map H.h (realizationPrism S (z, 1)) = SSet.toTop.map g z
    have ht : prismEndpointTime 1 = 1 := by
      apply Subtype.ext
      norm_num [prismEndpointTime]
    rw [← ht, realizationPrism_endpoint]
    erw [← TopCat.comp_app, ← SSet.toTop.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun f => SSet.toTop.map f) H.h₁) z

end AlgebraicSimplex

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

noncomputable def vertexChartPoint {m n : ℕ} (a : VertexTuple m n)
    (w : stdSimplex ℝ (Fin (m + 1))) : SSet.toTop.obj (vertexSimplicialSet n) :=
  realizedChart (m := Opposite.op (SimplexCategory.mk m)) (S := vertexSimplicialSet n) a (ULift.up w)

theorem vertexChartPoint_comp {l m n : ℕ} (f : Fin (l + 1) →o Fin (m + 1))
    (a : VertexTuple m n) (w : stdSimplex ℝ (Fin (l + 1))) :
    vertexChartPoint (VertexTuple.pullback f a) w = vertexChartPoint a (stdSimplex.map f w) :=
  realizedChart_comp (S := vertexSimplicialSet n) (SimplexCategory.mkHom f) a (ULift.up w)

theorem vertexChartPoint_reduce {m : ℕ}
    (w : stdSimplex ℝ (Fin (m + 1))) :
    ∃ (l : ℕ) (f : Fin (l + 1) →o Fin (m + 1)) (v : stdSimplex ℝ (Fin (l + 1))),
      (∀ i, v i ≠ 0) ∧ stdSimplex.map f v = w := by
  let x : ChainSimplex (Fin (m + 1)) := ⟨w, fun i j _ _ => le_total i j⟩
  obtain ⟨l, f, v, _, hv, he⟩ := exists_chainChart x
  exact ⟨l, f, v, hv, congrArg Subtype.val he⟩

theorem vertexChartPoint_eq_of_weights {m l n : ℕ}
    (a : VertexTuple m n) (b : VertexTuple l n)
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1)))
    (ha : Monotone a.val) (hbM : Monotone b.val) (hb : Function.Injective b.val)
    (hw : ∀ i, w i ≠ 0) (he : boundaryChart a w = boundaryChart b v) :
    vertexChartPoint a w = vertexChartPoint b v := by
  classical
  have hmap : stdSimplex.map a.val w = stdSimplex.map b.val v := congrArg Subtype.val he
  have hfactor (i : Fin (m + 1)) : ∃ j, b.val j = a.val i := by
    have h := stdSimplex_map_nonzero_at a.val w (hw i)
    rw [hmap] at h
    obtain ⟨j, hj, _⟩ := stdSimplex_map_nonzero b.val v h
    exact ⟨j, hj⟩
  choose q hq using hfactor
  let f : Fin (m + 1) →o Fin (l + 1) := ⟨q, by
    intro i j hij
    by_contra hn
    have hlt : q j < q i := lt_of_not_ge hn
    have hle : b.val (q j) ≤ b.val (q i) := hbM hlt.le
    have har : b.val (q i) ≤ b.val (q j) := by
      rw [hq, hq]
      exact ha hij
    exact hlt.ne (hb (le_antisymm hle har))⟩
  have hbf : b.val ∘ f = a.val := funext hq
  have hpush : stdSimplex.map f w = v := by
    have hs : stdSimplex.map b.val (stdSimplex.map f w) = stdSimplex.map b.val v := by
      rw [stdSimplex.map_comp_apply, hbf, hmap]
    let r := Function.invFun b.val
    have hr : r ∘ b.val = id := funext (Function.leftInverse_invFun hb)
    have hback (z : stdSimplex ℝ (Fin (l + 1))) :
        stdSimplex.map r (stdSimplex.map b.val z) = z := by
      rw [stdSimplex.map_comp_apply, hr, stdSimplex.map_id_apply]
    have h := congrArg (stdSimplex.map r) hs
    simpa only [hback] using h
  have hae : VertexTuple.pullback f b = a := Subtype.ext hbf
  rw [← hae, vertexChartPoint_comp, hpush]

theorem exists_increasing_boundaryRepresentative {n : ℕ} (x : SimplexBoundary n) :
    ∃ z : SSet.toTop.obj (vertexSimplicialSet n),
      ∃ (m : ℕ) (b : VertexTuple m n) (v : stdSimplex ℝ (Fin (m + 1))),
        Monotone b.val ∧ Function.Injective b.val ∧ boundaryChart b v = x ∧ vertexChartPoint b v = z := by
  obtain ⟨m, f, h, v, hf, _, he⟩ := exists_increasing_boundaryChart x
  exact ⟨vertexChartPoint ⟨f, h⟩ v, m, ⟨f, h⟩, v, f.monotone, hf, he, rfl⟩

noncomputable def boundarySection {n : ℕ} (x : SimplexBoundary n) :
    SSet.toTop.obj (vertexSimplicialSet n) :=
  Classical.choose (exists_increasing_boundaryRepresentative x)

theorem boundarySection_chart {m n : ℕ} (a : VertexTuple m n)
    (w : stdSimplex ℝ (Fin (m + 1))) (ha : Monotone a.val) :
    boundarySection (boundaryChart a w) = vertexChartPoint a w := by
  obtain ⟨l, b, v, hbM, hb, hv, he⟩ :=
    Classical.choose_spec (exists_increasing_boundaryRepresentative (boundaryChart a w))
  change vertexChartPoint b v = boundarySection (boundaryChart a w) at he
  rw [← he]
  obtain ⟨k, f, u, hu, hw⟩ := vertexChartPoint_reduce w
  have hh : boundaryChart (VertexTuple.pullback f a) u = boundaryChart b v := by
    rw [boundaryChart_natural, hw, hv]
  have h := vertexChartPoint_eq_of_weights (VertexTuple.pullback f a) b u v
    (ha.comp f.monotone) hbM hb hu hh
  rw [vertexChartPoint_comp, hw] at h
  exact h.symm

theorem boundarySection_rightInverse {n : ℕ} :
    Function.RightInverse (boundarySection (n := n)) (boundaryRealizationMap n) := by
  intro x
  obtain ⟨m, b, v, _, _, hv, he⟩ :=
    Classical.choose_spec (exists_increasing_boundaryRepresentative x)
  change vertexChartPoint b v = boundarySection x at he
  rw [← he]
  exact (boundaryRealizationMap_chart (m := Opposite.op (SimplexCategory.mk m)) b v).trans hv

theorem continuous_vertexChartPoint {m n : ℕ} (a : VertexTuple m n) :
    Continuous (vertexChartPoint a) :=
  (realizedChart (m := Opposite.op (SimplexCategory.mk m))
    (S := vertexSimplicialSet n) a).hom.continuous.comp Homeomorph.ulift.symm.continuous

theorem continuous_boundarySection (n : ℕ) : Continuous (boundarySection (n := n)) := by
  let I := Σ m : Fin (n + 1), {a : VertexTuple m.val n // Monotone a.val}
  let : Finite I := by
    change Finite (Σ m : Fin (n + 1), {a : VertexTuple m.val n // Monotone a.val})
    infer_instance
  rw [continuous_iff_isClosed]
  intro s hs
  let piece (i : I) := (boundaryChart i.2.val) '' (vertexChartPoint i.2.val ⁻¹' s)
  have he : boundarySection ⁻¹' s = ⋃ i : I, piece i := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, f, h, v, hf, _, hv⟩ := exists_increasing_boundaryChart x
      have hm : m < n + 1 := by
        have hcard := Fintype.card_le_of_injective f hf
        simpa using hcard
      let a : VertexTuple m n := ⟨f, h⟩
      refine Set.mem_iUnion.mpr ⟨⟨⟨m, hm⟩, ⟨a, f.monotone⟩⟩, v, ?_, hv⟩
      change vertexChartPoint a v ∈ s
      rw [← boundarySection_chart a v f.monotone, hv]
      exact hx
    · intro hx
      obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.mp hx
      change boundarySection (boundaryChart i.2.val v) ∈ s
      rw [boundarySection_chart _ _ i.2.property]
      exact hv
  rw [he]
  apply IsCompact.isClosed
  apply isCompact_iUnion
  intro i
  have hc : CompactSpace (stdSimplex ℝ (Fin (i.1.val + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  have hs' := hs.preimage (continuous_vertexChartPoint i.2.val)
  exact (hs'.isCompact).image (boundaryChart i.2.val).continuous

def joinedTuple {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i)) : VertexTuple (m + 1 + l) n :=
  ⟨Fin.append (m := m + 1) (n := l + 1) a.val b.val, by
    obtain ⟨i, ha, hb⟩ := h
    refine ⟨i, fun j => Fin.addCases (m := m + 1) (n := l + 1) ?_ ?_ j⟩
    · intro k
      simpa using ha k
    · intro k
      simpa using hb k⟩

noncomputable def joinedWeights {m l : ℕ} (w : stdSimplex ℝ (Fin m))
    (v : stdSimplex ℝ (Fin l)) (t : unitInterval) : stdSimplex ℝ (Fin (m + l)) :=
  let w' := stdSimplex.map (Fin.castAdd l) w
  let v' := stdSimplex.map (Fin.natAdd m) v
  ⟨(1 - t.val) • w'.val + t.val • v'.val,
    convex_stdSimplex ℝ _ w'.property v'.property (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _)⟩

theorem continuous_joinedWeights (m l : ℕ) :
    Continuous (fun x : stdSimplex ℝ (Fin m) × stdSimplex ℝ (Fin l) × unitInterval =>
      joinedWeights x.1 x.2.1 x.2.2) := by
  apply Continuous.subtype_mk
  have hw := continuous_subtype_val.comp
    ((stdSimplex.continuous_map (S := ℝ) (Fin.castAdd l)).comp
      (continuous_fst : Continuous (Prod.fst :
        stdSimplex ℝ (Fin m) × stdSimplex ℝ (Fin l) × unitInterval → stdSimplex ℝ (Fin m))))
  have hv := continuous_subtype_val.comp
    ((stdSimplex.continuous_map (S := ℝ) (Fin.natAdd m)).comp
      (continuous_snd.fst : Continuous (fun x : stdSimplex ℝ (Fin m) ×
        stdSimplex ℝ (Fin l) × unitInterval => x.2.1)))
  have ht : Continuous (fun x : stdSimplex ℝ (Fin m) × stdSimplex ℝ (Fin l) × unitInterval =>
      x.2.2.val) := continuous_subtype_val.comp continuous_snd.snd
  exact ((continuous_const.sub ht).smul hw).add (ht.smul hv)

@[simp] theorem joinedWeights_zero {m l : ℕ} (w : stdSimplex ℝ (Fin m))
    (v : stdSimplex ℝ (Fin l)) :
    joinedWeights w v 0 = stdSimplex.map (Fin.castAdd l) w := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
  simp

@[simp] theorem joinedWeights_one {m l : ℕ} (w : stdSimplex ℝ (Fin m))
    (v : stdSimplex ℝ (Fin l)) :
    joinedWeights w v 1 = stdSimplex.map (Fin.natAdd m) v := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
  simp

theorem map_joinedWeights {m l m' l' : ℕ} (f : Fin m → Fin m') (g : Fin l → Fin l')
    (h : Fin (m + l) → Fin (m' + l')) (hf : h ∘ Fin.castAdd l = Fin.castAdd l' ∘ f)
    (hg : h ∘ Fin.natAdd m = Fin.natAdd m' ∘ g)
    (w : stdSimplex ℝ (Fin m)) (v : stdSimplex ℝ (Fin l)) (t : unitInterval) :
    stdSimplex.map h (joinedWeights w v t) =
      joinedWeights (stdSimplex.map f w) (stdSimplex.map g v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ h
    ((1 - t.val) • (stdSimplex.map (Fin.castAdd l) w).val +
      t.val • (stdSimplex.map (Fin.natAdd m) v).val) =
    (1 - t.val) • (stdSimplex.map (Fin.castAdd l') (stdSimplex.map f w)).val +
      t.val • (stdSimplex.map (Fin.natAdd m') (stdSimplex.map g v)).val
  simp only [map_add, map_smul]
  change (1 - t.val) • (stdSimplex.map h (stdSimplex.map (Fin.castAdd l) w)).val +
    t.val • (stdSimplex.map h (stdSimplex.map (Fin.natAdd m) v)).val = _
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hf, hg,
    ← stdSimplex.map_comp_apply, ← stdSimplex.map_comp_apply]

noncomputable def joinedChart {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i)) :
    C(stdSimplex ℝ (Fin (m + 1)) × stdSimplex ℝ (Fin (l + 1)) × unitInterval,
      SSet.toTop.obj (vertexSimplicialSet n)) :=
  ⟨fun x => vertexChartPoint (joinedTuple a b h) (joinedWeights (m := m + 1) (l := l + 1) x.1 x.2.1 x.2.2),
    (continuous_vertexChartPoint (joinedTuple a b h)).comp (continuous_joinedWeights _ _)⟩

theorem joinedChart_zero {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i))
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1))) :
    joinedChart a b h (w, v, 0) = vertexChartPoint a w := by
  let f := (Fin.castAddOrderEmb (n := m + 1) (l + 1)).toOrderHom
  have ha : VertexTuple.pullback f (joinedTuple a b h) = a := by
    apply Subtype.ext
    funext j
    exact Fin.append_left a.val b.val j
  change vertexChartPoint (joinedTuple a b h) (joinedWeights (m := m + 1) (l := l + 1) w v 0) = _
  rw [joinedWeights_zero]
  exact (vertexChartPoint_comp f (joinedTuple a b h) w).symm.trans
    (congrArg (fun c => vertexChartPoint c w) ha)

theorem joinedChart_one {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i))
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1))) :
    joinedChart a b h (w, v, 1) = vertexChartPoint b v := by
  let f := (Fin.natAddOrderEmb (m := l + 1) (m + 1)).toOrderHom
  have hb : VertexTuple.pullback f (joinedTuple a b h) = b := by
    apply Subtype.ext
    funext j
    exact Fin.append_right a.val b.val j
  change vertexChartPoint (joinedTuple a b h) (joinedWeights (m := m + 1) (l := l + 1) w v 1) = _
  rw [joinedWeights_one]
  exact (vertexChartPoint_comp f (joinedTuple a b h) v).symm.trans
    (congrArg (fun c => vertexChartPoint c v) hb)

def joinedOrderHom {m l m' l' : ℕ} (f : Fin m →o Fin m') (g : Fin l →o Fin l') :
    Fin (m + l) →o Fin (m' + l') where
  toFun := Fin.append (Fin.castAdd l' ∘ f) (Fin.natAdd m' ∘ g)
  monotone' := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    case left.left i j =>
      intro h
      simp only [Fin.append_left, Function.comp_apply]
      exact (Fin.strictMono_castAdd l').monotone (f.monotone h)
    case left.right i j =>
      intro _
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
      change (f i).val ≤ m' + (g j).val
      have := (f i).isLt
      omega
    case right.left i j =>
      intro h
      change m + i.val ≤ j.val at h
      omega
    case right.right i j =>
      intro h
      simpa using g.monotone (by simpa using h)

@[simp] theorem joinedOrderHom_left {m l m' l' : ℕ} (f : Fin m →o Fin m')
    (g : Fin l →o Fin l') (i : Fin m) :
    joinedOrderHom f g (Fin.castAdd l i) = Fin.castAdd l' (f i) :=
  Fin.append_left _ _ i

@[simp] theorem joinedOrderHom_right {m l m' l' : ℕ} (f : Fin m →o Fin m')
    (g : Fin l →o Fin l') (i : Fin l) :
    joinedOrderHom f g (Fin.natAdd m i) = Fin.natAdd m' (g i) :=
  Fin.append_right _ _ i

theorem joinedChart_natural {m l m' l' n : ℕ}
    (f : Fin (m + 1) →o Fin (m' + 1)) (g : Fin (l + 1) →o Fin (l' + 1))
    (a : VertexTuple m' n) (b : VertexTuple l' n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i))
    (h' : ∃ i, (∀ j, (VertexTuple.pullback f a).val j ≠ i) ∧
      (∀ j, (VertexTuple.pullback g b).val j ≠ i))
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1))) (t : unitInterval) :
    joinedChart (VertexTuple.pullback f a) (VertexTuple.pullback g b) h' (w, v, t) =
      joinedChart a b h (stdSimplex.map f w, stdSimplex.map g v, t) := by
  let u := joinedOrderHom f g
  have he : VertexTuple.pullback u (joinedTuple a b h) =
      joinedTuple (VertexTuple.pullback f a) (VertexTuple.pullback g b) h' := by
    apply Subtype.ext
    funext j
    refine Fin.addCases (m := m + 1) (n := l + 1) ?_ ?_ j
    · intro i
      change Fin.append a.val b.val (u (Fin.castAdd (l + 1) i)) =
        Fin.append (a.val ∘ f) (b.val ∘ g) (Fin.castAdd (l + 1) i)
      simp [u]
    · intro i
      change Fin.append a.val b.val (u (Fin.natAdd (m + 1) i)) =
        Fin.append (a.val ∘ f) (b.val ∘ g) (Fin.natAdd (m + 1) i)
      simp [u]
  change vertexChartPoint _ (joinedWeights (m := m + 1) (l := l + 1) w v t) =
    vertexChartPoint _ (joinedWeights (m := m' + 1) (l := l' + 1) _ _ t)
  rw [← he, vertexChartPoint_comp]
  congr 1
  apply map_joinedWeights f g u
  · funext j
    simp [u]
  · funext j
    simp [u]

end AlgebraicSimplex

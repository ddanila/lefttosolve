import Mathlib

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

universe u

abbrev CoordinateRing (m : ℕ) := MvPolynomial (Fin m) (ULift ℤ)

/-- Eliminate coordinate zero using the relation that all coordinates sum to one. -/
noncomputable def barycentric (m : ℕ) : Fin (m + 1) → CoordinateRing m :=
  Fin.cases (1 - ∑ j : Fin m, MvPolynomial.X j) MvPolynomial.X

@[simp] theorem sum_barycentric (m : ℕ) :
    ∑ j : Fin (m + 1), barycentric m j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [barycentric]

/-- Pulling back a vertex coordinate adds the coordinates in its fiber. -/
noncomputable def fiberCoordinate {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) : CoordinateRing m :=
  ∑ j : Fin (m + 1), if f j = i then barycentric m j else 0

@[simp] theorem sum_fiberCoordinate {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ∑ i : Fin (n + 1), fiberCoordinate f i = 1 := by
  unfold fiberCoordinate
  rw [Finset.sum_comm]
  simp

noncomputable def pullback {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    CoordinateRing n →+* CoordinateRing m :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => fiberCoordinate f j.succ)

@[simp] theorem pullback_barycentric {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback f (barycentric n i) = fiberCoordinate f i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have total := sum_fiberCoordinate f
    rw [Fin.sum_univ_succ] at total
    simp [barycentric, pullback, map_sum]
    exact sub_eq_of_eq_add total.symm
  · simp [barycentric, pullback]

@[simp] theorem fiberCoordinate_id (m : ℕ) (i : Fin (m + 1)) :
    fiberCoordinate id i = barycentric m i := by
  simp [fiberCoordinate]

@[simp] theorem pullback_id (m : ℕ) : pullback (m := m) id = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pullback]
  · intro j
    simpa [barycentric] using pullback_barycentric (m := m) id j.succ

theorem pullback_fiberCoordinate {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback f (fiberCoordinate g i) = fiberCoordinate (g ∘ f) i := by
  simp only [fiberCoordinate, map_sum, apply_ite (pullback f), map_zero, pullback_barycentric]
  rw [show (∑ k : Fin (m + 1), if g k = i then
      (∑ j : Fin (l + 1), if f j = k then barycentric l j else 0) else 0) =
      (∑ k : Fin (m + 1), ∑ j : Fin (l + 1),
        if g k = i then if f j = k then barycentric l j else 0 else 0) by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : g k = i <;> simp [h]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∑ k : Fin (m + 1),
      if g k = i then if f j = k then barycentric l j else 0 else 0) =
      (∑ k : Fin (m + 1), if f j = k then
        (if g k = i then barycentric l j else 0) else 0) by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : f j = k <;> simp [h]]
  simp

theorem pullback_comp {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) :
    pullback (g ∘ f) = (pullback f).comp (pullback g) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pullback]
  · intro j
    simpa [barycentric, pullback, RingHom.comp_apply] using
      (pullback_fiberCoordinate f g j.succ).symm

/-- The simplex operators act contravariantly on the affine coordinate rings. -/
noncomputable def coordinateRings : SimplexCategoryᵒᵖ ⥤ CommRingCat where
  obj m := CommRingCat.of (CoordinateRing m.unop.len)
  map f := CommRingCat.ofHom (pullback f.unop.toOrderHom)
  map_id m := by
    change CommRingCat.ofHom (pullback (m := m.unop.len) id) = _
    rw [pullback_id]
    rfl
  map_comp f g := by
    change CommRingCat.ofHom (pullback (f.unop.toOrderHom ∘ g.unop.toOrderHom)) = _
    rw [pullback_comp]
    rfl

noncomputable def schemes : SimplexCategory ⥤ AlgebraicGeometry.Scheme :=
  coordinateRings.rightOp ⋙ AlgebraicGeometry.Scheme.Spec

/-- A tuple summing to one lands in the boundary precisely when it lands in some facet. -/
theorem boundary_iff {m k : ℕ} (coordinates : Fin k → CoordinateRing.{u} m) :
    (∏ i, coordinates i) = 0 ↔ ∃ i, coordinates i = 0 := by
  let : IsDomain (ULift.{u} ℤ) := ULift.ringEquiv.injective.isDomain _
  rw [Finset.prod_eq_zero_iff]
  simp

noncomputable def boundaryIdeal (n : ℕ) : Ideal (CoordinateRing.{u} n) :=
  Ideal.span {∏ i : Fin (n + 1), barycentric n i}

abbrev BoundaryRing (n : ℕ) := CoordinateRing.{u} n ⧸ boundaryIdeal n

noncomputable def boundaryScheme (n : ℕ) : AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of (BoundaryRing.{u} n)))

noncomputable def boundaryCoordinate (n : ℕ) (i : Fin (n + 1)) : BoundaryRing.{u} n :=
  Ideal.Quotient.mk (boundaryIdeal n) (barycentric n i)

@[simp] theorem sum_boundaryCoordinate (n : ℕ) :
    ∑ i, boundaryCoordinate n i = (1 : BoundaryRing.{u} n) := by
  simp [boundaryCoordinate, ← map_sum]

@[simp] theorem prod_boundaryCoordinate (n : ℕ) :
    ∏ i, boundaryCoordinate n i = (0 : BoundaryRing.{u} n) := by
  simp only [boundaryCoordinate]
  rw [← map_prod, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

abbrev BoundaryTuple (m n : ℕ) :=
  {a : Fin (n + 1) → CoordinateRing.{u} m // (∑ i, a i) = 1 ∧ ∃ i, a i = 0}

noncomputable def tupleOfHom {m n : ℕ} (f : BoundaryRing.{u} n →+* CoordinateRing.{u} m) :
    BoundaryTuple.{u} m n :=
  ⟨fun i => f (boundaryCoordinate n i),
   by rw [← map_sum, sum_boundaryCoordinate, map_one],
   (boundary_iff _).mp (by rw [← map_prod, prod_boundaryCoordinate, map_zero])⟩

noncomputable def evalCoordinates {m n : ℕ} (a : Fin (n + 1) → CoordinateRing.{u} m) :
    CoordinateRing.{u} n →+* CoordinateRing.{u} m :=
  MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun j => a j.succ)

theorem evalCoordinates_barycentric {m n : ℕ} {a : Fin (n + 1) → CoordinateRing.{u} m}
    (h : ∑ i, a i = 1) (i : Fin (n + 1)) :
    evalCoordinates a (barycentric n i) = a i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_succ] at h
    simp [barycentric, evalCoordinates]
    exact sub_eq_of_eq_add h.symm
  · simp [barycentric, evalCoordinates]

noncomputable def homOfTuple {m n : ℕ} (a : BoundaryTuple.{u} m n) :
    BoundaryRing.{u} n →+* CoordinateRing.{u} m :=
  Ideal.Quotient.lift (boundaryIdeal n) (evalCoordinates a.val) <| by
    change boundaryIdeal n ≤ RingHom.ker (evalCoordinates a.val)
    rw [boundaryIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_prod]
    simpa only [evalCoordinates_barycentric a.property.1] using
      (boundary_iff a.val).mpr a.property.2

@[simp] theorem homOfTuple_coordinate {m n : ℕ} (a : BoundaryTuple.{u} m n) (i : Fin (n + 1)) :
    homOfTuple a (boundaryCoordinate n i) = a.val i := by
  exact evalCoordinates_barycentric a.property.1 i

theorem boundaryHom_ext {m n : ℕ} {f g : BoundaryRing.{u} n →+* CoordinateRing.{u} m}
    (h : ∀ i, f (boundaryCoordinate n i) = g (boundaryCoordinate n i)) : f = g := by
  let q := Ideal.Quotient.mk (boundaryIdeal.{u} n)
  have heq : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((f.comp q).comp MvPolynomial.C) r = ((g.comp q).comp MvPolynomial.C) r
      rw [show r = (r.down : ULift ℤ) from rfl, map_intCast, map_intCast]
    · intro j
      simpa [q, boundaryCoordinate, barycentric] using h j.succ
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun heq y

noncomputable def boundaryHomEquiv (m n : ℕ) :
    (BoundaryRing.{u} n →+* CoordinateRing.{u} m) ≃ BoundaryTuple.{u} m n where
  toFun := tupleOfHom
  invFun := homOfTuple
  left_inv f := by
    apply boundaryHom_ext
    intro i
    rw [homOfTuple_coordinate]
    rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    exact homOfTuple_coordinate a i

noncomputable def boundarySchemeHomEquiv (m : SimplexCategory) (n : ℕ) :
    (schemes.{u}.obj m ⟶ boundaryScheme.{u} n) ≃ BoundaryTuple.{u} m.len n := by
  let source := CommRingCat.of (CoordinateRing.{u} m.len)
  let target := CommRingCat.of (BoundaryRing.{u} n)
  change (AlgebraicGeometry.Scheme.Spec.obj (Opposite.op source) ⟶
    AlgebraicGeometry.Scheme.Spec.obj (Opposite.op target)) ≃ _
  exact AlgebraicGeometry.Spec.fullyFaithful.homEquiv.symm.trans <|
    (show (Opposite.op source ⟶ Opposite.op target) ≃
        (BoundaryRing.{u} n →+* CoordinateRing.{u} m.len) from
      { toFun := fun f => f.unop.hom
        invFun := fun f => (CommRingCat.ofHom f).op
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (boundaryHomEquiv m.len n)

noncomputable def BoundaryTuple.pullback {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : BoundaryTuple.{u} m n) : BoundaryTuple.{u} l n :=
  ⟨fun i => AlgebraicSimplex.pullback f (a.val i),
   by rw [← map_sum, a.property.1, map_one],
   by
     obtain ⟨i, hi⟩ := a.property.2
     exact ⟨i, by simp [hi]⟩⟩

noncomputable def tupleSimplicialSet (n : ℕ) : SSet.{u} where
  obj m := BoundaryTuple.{u} m.unop.len n
  map f := ↾BoundaryTuple.pullback f.unop.toOrderHom
  map_id m := by
    ext : 2
    funext a
    apply Subtype.ext
    funext i
    change pullback (m := m.unop.len) id (a.val i) = a.val i
    rw [pullback_id]
    rfl
  map_comp f g := by
    ext : 2
    funext a
    apply Subtype.ext
    funext i
    change pullback (f.unop.toOrderHom ∘ g.unop.toOrderHom) (a.val i) = _
    rw [pullback_comp]
    rfl

theorem boundarySchemeHomEquiv_natural {l m : SimplexCategory} (f : l ⟶ m) (n : ℕ)
    (a : schemes.{u}.obj m ⟶ boundaryScheme.{u} n) :
    boundarySchemeHomEquiv l n (schemes.map f ≫ a) =
      BoundaryTuple.pullback f.toOrderHom (boundarySchemeHomEquiv m n a) := by
  apply Subtype.ext
  funext i
  let ff := AlgebraicGeometry.Spec.fullyFaithful
  change AlgebraicGeometry.Scheme.Spec.obj (coordinateRings.rightOp.obj m) ⟶
    AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of (BoundaryRing.{u} n))) at a
  change (ff.preimage (AlgebraicGeometry.Scheme.Spec.map (coordinateRings.rightOp.map f) ≫ a)).unop.hom (boundaryCoordinate n i) =
    pullback f.toOrderHom ((ff.preimage a).unop.hom (boundaryCoordinate n i))
  rw [ff.preimage_comp]
  rw [ff.preimage_map]
  rfl

noncomputable def boundarySingularIso (n : ℕ) :
    schemes.{u}.op ⋙ yoneda.obj (boundaryScheme.{u} n) ≅ tupleSimplicialSet.{u} n :=
  NatIso.ofComponents (fun m => (boundarySchemeHomEquiv m.unop n).toIso) (by
    intro l m f
    ext : 2
    funext a
    exact boundarySchemeHomEquiv_natural f.unop n a)

/-- Evaluate at a vertex by pulling back along the corresponding zero-simplex. -/
noncomputable def vertexEval {m : ℕ} (j : Fin (m + 1)) :
    CoordinateRing.{u} m →+* CoordinateRing.{u} 0 :=
  pullback (fun _ => j)

@[simp] theorem vertexEval_pullback {l m : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (j : Fin (l + 1)) (p : CoordinateRing.{u} m) :
    vertexEval j (pullback f p) = vertexEval (f j) p := by
  exact DFunLike.congr_fun (pullback_comp (fun _ : Fin (0 + 1) => j) f).symm p

abbrev VertexTuple (m n : ℕ) :=
  {v : Fin (m + 1) → Fin (n + 1) // ∃ i, ∀ j, v j ≠ i}

def VertexTuple.pullback {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (v : VertexTuple m n) : VertexTuple l n :=
  ⟨v.val ∘ f, by
    obtain ⟨i, hi⟩ := v.property
    exact ⟨i, fun j => hi (f j)⟩⟩

def vertexSimplicialSet (n : ℕ) : SSet where
  obj m := VertexTuple m.unop.len n
  map f := ↾VertexTuple.pullback f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def nonzeroIndices {m n : ℕ} (a : BoundaryTuple.{u} m n) (j : Fin (m + 1)) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i => vertexEval j (a.val i) ≠ 0)

theorem nonzeroIndices_nonempty {m n : ℕ} (a : BoundaryTuple.{u} m n) (j : Fin (m + 1)) :
    (nonzeroIndices a j).Nonempty := by
  classical
  by_contra h
  have he (i : Fin (n + 1)) : vertexEval j (a.val i) = 0 := by
    by_contra hi
    exact h ⟨i, by simp [nonzeroIndices, hi]⟩
  have hsum : ∑ i, vertexEval j (a.val i) = 1 := by rw [← map_sum, a.property.1, map_one]
  simp [he] at hsum

noncomputable def selectVertices {m n : ℕ} (a : BoundaryTuple.{u} m n) : VertexTuple m n :=
  ⟨fun j => (nonzeroIndices a j).min' (nonzeroIndices_nonempty a j), by
    classical
    obtain ⟨i, hi⟩ := a.property.2
    refine ⟨i, fun j hj => ?_⟩
    have hm := Finset.min'_mem (nonzeroIndices a j) (nonzeroIndices_nonempty a j)
    change (nonzeroIndices a j).min' (nonzeroIndices_nonempty a j) = i at hj
    rw [hj] at hm
    simp [nonzeroIndices, hi] at hm⟩

theorem selectVertices_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : BoundaryTuple.{u} m n) :
    selectVertices (BoundaryTuple.pullback f a) = VertexTuple.pullback f (selectVertices a) := by
  classical
  apply Subtype.ext
  funext j
  have h : nonzeroIndices (BoundaryTuple.pullback f a) j = nonzeroIndices a (f j) := by
    ext i
    simp [nonzeroIndices, BoundaryTuple.pullback]
  change (nonzeroIndices (BoundaryTuple.pullback f a) j).min' (nonzeroIndices_nonempty _ _) =
    (nonzeroIndices a (f j)).min' (nonzeroIndices_nonempty _ _)
  congr

noncomputable def vertexSelection (n : ℕ) :
    tupleSimplicialSet.{0} n ⟶ vertexSimplicialSet n where
  app _ := ↾selectVertices
  naturality := by
    intro _ _ f
    ext : 2
    funext a
    exact selectVertices_natural f.unop.toOrderHom a

noncomputable def affineTuple {m n : ℕ} (v : VertexTuple m n) : BoundaryTuple.{u} m n :=
  ⟨fiberCoordinate v.val, sum_fiberCoordinate v.val, by
    obtain ⟨i, hi⟩ := v.property
    exact ⟨i, by simp [fiberCoordinate, hi]⟩⟩

theorem affineTuple_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (v : VertexTuple m n) :
    affineTuple.{u} (VertexTuple.pullback f v) = BoundaryTuple.pullback f (affineTuple v) := by
  apply Subtype.ext
  funext i
  exact (pullback_fiberCoordinate f v.val i).symm

@[simp] theorem vertexEval_affineTuple {m n : ℕ} (v : VertexTuple m n)
    (j : Fin (m + 1)) (i : Fin (n + 1)) :
    vertexEval j ((affineTuple.{u} v).val i) = if v.val j = i then 1 else 0 := by
  change pullback (fun _ : Fin (0 + 1) => j) (fiberCoordinate v.val i) = _
  rw [pullback_fiberCoordinate]
  have h : barycentric 0 (0 : Fin (0 + 1)) = (1 : CoordinateRing.{u} 0) := by
    simpa using sum_barycentric.{u} 0
  simp [fiberCoordinate, h]

theorem selectVertices_affineTuple {m n : ℕ} (v : VertexTuple m n) :
    selectVertices (affineTuple.{u} v) = v := by
  classical
  apply Subtype.ext
  funext j
  have hm := Finset.min'_mem (nonzeroIndices (affineTuple.{u} v) j) (nonzeroIndices_nonempty _ _)
  have he (i : Fin (n + 1)) :
      i ∈ nonzeroIndices (affineTuple.{u} v) j ↔ i = v.val j := by
    by_cases h : v.val j = i <;> simp [nonzeroIndices, h, eq_comm]
  exact (he _).mp hm

noncomputable def affineSection (n : ℕ) :
    vertexSimplicialSet n ⟶ tupleSimplicialSet.{0} n where
  app _ := ↾affineTuple
  naturality := by
    intro _ _ f
    ext : 2
    funext a
    exact affineTuple_natural f.unop.toOrderHom a

@[simp] theorem affineSection_vertexSelection (n : ℕ) :
    affineSection n ≫ vertexSelection n = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  ext : 2
  funext v
  exact selectVertices_affineTuple v

theorem selectVertices_avoids_zero {m n : ℕ} (a : BoundaryTuple.{u} m n)
    (i : Fin (n + 1)) (hi : a.val i = 0) (j : Fin (m + 1)) :
    (selectVertices a).val j ≠ i := by
  classical
  intro hj
  change (nonzeroIndices a j).min' (nonzeroIndices_nonempty a j) = i at hj
  have hm := Finset.min'_mem (nonzeroIndices a j) (nonzeroIndices_nonempty a j)
  rw [hj] at hm
  simp [nonzeroIndices, hi] at hm

noncomputable def interpolate {m n : ℕ} (p : CoordinateRing.{u} m)
    (a : BoundaryTuple.{u} m n) : BoundaryTuple.{u} m n :=
  ⟨fun i => (1 - p) * a.val i + p * (affineTuple (selectVertices a)).val i, by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, a.property.1,
      (affineTuple (selectVertices a)).property.1, mul_one, sub_add_cancel], by
    obtain ⟨i, hi⟩ := a.property.2
    have hz : (affineTuple.{u} (selectVertices a)).val i = 0 := by
      change fiberCoordinate (selectVertices a).val i = 0
      simp [fiberCoordinate, selectVertices_avoids_zero a i hi]
    exact ⟨i, by simp [hi, hz]⟩⟩

@[simp] theorem interpolate_zero {m n : ℕ} (a : BoundaryTuple.{u} m n) :
    interpolate 0 a = a := by
  apply Subtype.ext
  funext i
  simp [interpolate]

@[simp] theorem interpolate_one {m n : ℕ} (a : BoundaryTuple.{u} m n) :
    interpolate 1 a = affineTuple (selectVertices a) := by
  apply Subtype.ext
  funext i
  simp [interpolate]

theorem interpolate_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (p : CoordinateRing.{u} m) (a : BoundaryTuple.{u} m n) :
    interpolate (pullback f p) (BoundaryTuple.pullback f a) =
      BoundaryTuple.pullback f (interpolate p a) := by
  apply Subtype.ext
  funext i
  simp only [interpolate, selectVertices_natural, affineTuple_natural]
  simp [BoundaryTuple.pullback]

open scoped MonoidalCategory Simplicial

noncomputable def intervalParameter {m : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet).obj m) :
    CoordinateRing m.unop.len :=
  fiberCoordinate (SSet.stdSimplex.objEquiv e).toOrderHom 1

noncomputable def interpolationMap (n : ℕ) :
    tupleSimplicialSet.{0} n ⊗ Δ[1] ⟶ tupleSimplicialSet.{0} n where
  app _ := ↾fun pair => interpolate (intervalParameter pair.2) pair.1
  naturality := by
    intro l m f
    ext : 2
    funext a
    change interpolate (fiberCoordinate
      ((SSet.stdSimplex.objEquiv a.2).toOrderHom ∘ f.unop.toOrderHom) 1)
      (BoundaryTuple.pullback f.unop.toOrderHom a.1) =
      BoundaryTuple.pullback f.unop.toOrderHom (interpolate (intervalParameter a.2) a.1)
    rw [← pullback_fiberCoordinate]
    exact interpolate_natural _ _ _

noncomputable def interpolationHomotopy (n : ℕ) :
    SSet.Homotopy (𝟙 (tupleSimplicialSet.{0} n)) (vertexSelection n ≫ affineSection n) where
  h := interpolationMap n
  h₀ := by
    apply NatTrans.ext
    funext m
    ext : 2
    funext a
    change interpolate (fiberCoordinate (fun _ : Fin (m.unop.len + 1) => (0 : Fin 2)) 1) a = a
    simpa [fiberCoordinate] using interpolate_zero a
  h₁ := by
    apply NatTrans.ext
    funext m
    ext : 2
    funext a
    change interpolate (fiberCoordinate (fun _ : Fin (m.unop.len + 1) => (1 : Fin 2)) 1) a =
      affineTuple (selectVertices a)
    simpa [fiberCoordinate] using interpolate_one a
  rel := by
    apply NatTrans.ext
    funext m
    ext : 2
    funext a
    exact a.1.property.elim

end AlgebraicSimplex

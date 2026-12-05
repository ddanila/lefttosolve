import «problems».«mo-314570».Classification
import «problems».«mo-314570».Product

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w

section ProductIndecomposables

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D]

/-- Pair two isomorphisms in the product category. -/
def pairIso {X Y : C} {S T : D} (e : X ≅ Y) (f : S ≅ T) :
    ((X, S) : C × D) ≅ (Y, T) where
  hom := (e.hom, f.hom)
  inv := (e.inv, f.inv)
  hom_inv_id := Prod.ext e.hom_inv_id f.hom_inv_id
  inv_hom_id := Prod.ext e.inv_hom_id f.inv_hom_id

theorem productIsZero_iff (X : C × D) : IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

instance [HasZeroObject C] [HasZeroObject D] : HasZeroObject (C × D) where
  zero := ⟨(0, 0), (productIsZero_iff _).mpr ⟨isZero_zero C, isZero_zero D⟩⟩

/-- The coordinatewise binary bicone. -/
noncomputable def productBinaryBicone
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (X Y : C × D) : BinaryBicone X Y where
  pt := (X.1 ⊞ Y.1, X.2 ⊞ Y.2)
  fst := (biprod.fst, biprod.fst)
  snd := (biprod.snd, biprod.snd)
  inl := (biprod.inl, biprod.inl)
  inr := (biprod.inr, biprod.inr)
  inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
  inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
  inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
  inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd

private theorem productBinaryBicone_total [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (X Y : C × D) :
    (productBinaryBicone X Y).fst ≫ (productBinaryBicone X Y).inl +
      (productBinaryBicone X Y).snd ≫ (productBinaryBicone X Y).inr =
        𝟙 (productBinaryBicone X Y).pt :=
  Prod.ext biprod.total biprod.total

instance productCategoryHasBinaryBiproducts
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] : HasBinaryBiproducts (C × D) where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (productBinaryBicone X Y) (productBinaryBicone_total X Y)

/-- Biproducts are computed in each coordinate of a product category. -/
noncomputable def productBiprodIso [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (X Y : C × D) : ((X.1 ⊞ Y.1, X.2 ⊞ Y.2) : C × D) ≅ X ⊞ Y :=
  biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal _ (productBinaryBicone_total X Y))

variable [HasZeroObject C] [HasZeroObject D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]

/-- An indecomposable in a product category is supported in one factor. -/
theorem productIndecomposable_iff (X : C) (Y : D) :
    Indecomposable ((X, Y) : C × D) ↔
      (Indecomposable X ∧ IsZero Y) ∨ (IsZero X ∧ Indecomposable Y) := by
  constructor
  · intro h
    let e : ((X, Y) : C × D) ≅ ((X, 0) : C × D) ⊞ (0, Y) :=
      pairIso (isoBiprodZero (isZero_zero C)) (isoZeroBiprod (isZero_zero D)) ≪≫
        productBiprodIso (X, 0) (0, Y)
    rcases h.2 _ _ e with hX | hY
    · have hX := ((productIsZero_iff _).mp hX).1
      refine Or.inr ⟨hX, fun hY => h.1 ((productIsZero_iff _).mpr ⟨hX, hY⟩), ?_⟩
      intro A B eAB
      let e' : ((X, Y) : C × D) ≅ ((X, A) : C × D) ⊞ (0, B) :=
        pairIso (isoBiprodZero (isZero_zero C)) eAB ≪≫ productBiprodIso (X, A) (0, B)
      exact (h.2 _ _ e').imp (fun hz => ((productIsZero_iff _).mp hz).2)
        (fun hz => ((productIsZero_iff _).mp hz).2)
    · have hY := ((productIsZero_iff _).mp hY).2
      refine Or.inl ⟨⟨fun hX => h.1 ((productIsZero_iff _).mpr ⟨hX, hY⟩), ?_⟩, hY⟩
      intro A B eAB
      let e' : ((X, Y) : C × D) ≅ ((A, Y) : C × D) ⊞ (B, 0) :=
        pairIso eAB (isoBiprodZero (isZero_zero D)) ≪≫ productBiprodIso (A, Y) (B, 0)
      exact (h.2 _ _ e').imp (fun hz => ((productIsZero_iff _).mp hz).1)
        (fun hz => ((productIsZero_iff _).mp hz).1)
  · rintro (⟨hX, hY⟩ | ⟨hX, hY⟩)
    · refine ⟨fun h => hX.1 ((productIsZero_iff _).mp h).1, ?_⟩
      intro A B e
      have h₁ : X ≅ A.1 ⊞ B.1 := (CategoryTheory.Prod.fst C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have h₂ : Y ≅ A.2 ⊞ B.2 := (CategoryTheory.Prod.snd C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have hAB := (biprod_isZero_iff _ _).mp (hY.of_iso h₂.symm)
      exact (hX.2 _ _ h₁).imp
        (fun h => (productIsZero_iff _).mpr ⟨h, hAB.1⟩)
        (fun h => (productIsZero_iff _).mpr ⟨h, hAB.2⟩)
    · refine ⟨fun h => hY.1 ((productIsZero_iff _).mp h).2, ?_⟩
      intro A B e
      have h₁ : X ≅ A.1 ⊞ B.1 := (CategoryTheory.Prod.fst C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have h₂ : Y ≅ A.2 ⊞ B.2 := (CategoryTheory.Prod.snd C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have hAB := (biprod_isZero_iff _ _).mp (hX.of_iso h₁.symm)
      exact (hY.2 _ _ h₂).imp
        (fun h => (productIsZero_iff _).mpr ⟨hAB.1, h⟩)
        (fun h => (productIsZero_iff _).mpr ⟨hAB.2, h⟩)

end ProductIndecomposables

section TwoLines

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]

/-- The stalk at a given position on the directed integer line. -/
noncomputable def arrowLineObject (z : ℤ) : DerivedCategory (ModuleCat.{u} (OneArrow k)) :=
  let a := standardArrowLineIndex.symm z
  (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) a.1).obj (standardArrowModule k a.2)

theorem arrowLineObject_nonzeroHom_iff (z w : ℤ) :
    (∃ f : arrowLineObject k z ⟶ arrowLineObject k w, f ≠ 0) ↔ w = z ∨ w = z + 1 := by
  let a := standardArrowLineIndex.symm z
  let b := standardArrowLineIndex.symm w
  have ha : -3 * a.1 + (a.2.val : ℤ) = z := standardArrowLineIndex.apply_symm_apply z
  have hb : -3 * b.1 + (b.2.val : ℤ) = w := standardArrowLineIndex.apply_symm_apply w
  have h := standardArrowStalk_nonzeroHom_iff k a.1 b.1 a.2 b.2
  rw [ha, hb] at h
  exact h

abbrev ArrowDerived (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] :=
  DerivedCategory (ModuleCat.{u} (OneArrow k))

local notation "Dₖ" => ArrowDerived k

/-- The standard representatives of the two product-category components. -/
noncomputable def twoLineObject (b : Bool) (z : ℤ) : Dₖ × Dₖ :=
  if b then (0, arrowLineObject k z) else (arrowLineObject k z, 0)

private theorem pairedHom_nonzero_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] {X Y : C × D} :
    (∃ f : X ⟶ Y, f ≠ 0) ↔
      (∃ f : X.1 ⟶ Y.1, f ≠ 0) ∨ ∃ f : X.2 ⟶ Y.2, f ≠ 0 := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    by_cases h : f.1 = 0
    · exact Or.inr ⟨f.2, fun h₂ => hf (Prod.ext h h₂)⟩
    · exact Or.inl ⟨f.1, h⟩
  · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
    · exact ⟨(f, 0), fun h => hf (congrArg Prod.fst h)⟩
    · exact ⟨(0, f), fun h => hf (congrArg Prod.snd h)⟩

private theorem no_nonzero_from_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] (X : C) : ¬∃ f : (0 : C) ⟶ X, f ≠ 0 := by
  rintro ⟨f, hf⟩
  exact hf ((isZero_zero C).eq_of_src _ _)

private theorem no_nonzero_to_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] (X : C) : ¬∃ f : X ⟶ (0 : C), f ≠ 0 := by
  rintro ⟨f, hf⟩
  exact hf ((isZero_zero C).eq_of_tgt _ _)

/-- The nonzero-morphism graph has two disjoint directed lines. -/
theorem twoLineObject_nonzeroHom_iff (b b' : Bool) (z w : ℤ) :
    (∃ f : twoLineObject k b z ⟶ twoLineObject k b' w, f ≠ 0) ↔
      b = b' ∧ (w = z ∨ w = z + 1) := by
  rw [pairedHom_nonzero_iff]
  cases b <;> cases b'
  · change ((∃ f : arrowLineObject k z ⟶ arrowLineObject k w, f ≠ 0) ∨
      ∃ f : (0 : Dₖ) ⟶ 0, f ≠ 0) ↔ _
    simp only [arrowLineObject_nonzeroHom_iff, iff_false_intro (no_nonzero_from_zero (0 : Dₖ)),
      or_false, true_and]
  · change ((∃ f : arrowLineObject k z ⟶ (0 : Dₖ), f ≠ 0) ∨
      ∃ f : (0 : Dₖ) ⟶ arrowLineObject k w, f ≠ 0) ↔ _
    simp only [iff_false_intro (no_nonzero_to_zero (arrowLineObject k z)),
      iff_false_intro (no_nonzero_from_zero (arrowLineObject k w)), Bool.false_eq_true, false_or, false_and]
  · change ((∃ f : (0 : Dₖ) ⟶ arrowLineObject k w, f ≠ 0) ∨
      ∃ f : arrowLineObject k z ⟶ (0 : Dₖ), f ≠ 0) ↔ _
    simp only [iff_false_intro (no_nonzero_to_zero (arrowLineObject k z)),
      iff_false_intro (no_nonzero_from_zero (arrowLineObject k w)), Bool.true_eq_false, false_or, false_and]
  · change ((∃ f : (0 : Dₖ) ⟶ 0, f ≠ 0) ∨
      ∃ f : arrowLineObject k z ⟶ arrowLineObject k w, f ≠ 0) ↔ _
    simp only [arrowLineObject_nonzeroHom_iff, iff_false_intro (no_nonzero_from_zero (0 : Dₖ)),
      false_or, true_and]

/-- Every indecomposable of the product has one of the two standard positions. -/
theorem productArrowIndecomposable_isTwoLineObject (X : Dₖ × Dₖ) (h : Indecomposable X) :
    ∃ b z, Nonempty (X ≅ twoLineObject k b z) := by
  obtain ⟨X, Y⟩ := X
  rcases (productIndecomposable_iff X Y).mp h with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · obtain ⟨n, i, ⟨e⟩⟩ := oneArrowDerivedIndecomposable_isStalk k X hX
    let z := standardArrowLineIndex (n, i)
    have hzi : standardArrowLineIndex.symm z = (n, i) := standardArrowLineIndex.symm_apply_apply _
    refine ⟨false, z, ⟨pairIso ?_ (hY.isoZero)⟩⟩
    simpa only [arrowLineObject, hzi, DerivedCategory.Q_obj_single_obj] using e
  · obtain ⟨n, i, ⟨e⟩⟩ := oneArrowDerivedIndecomposable_isStalk k Y hY
    let z := standardArrowLineIndex (n, i)
    have hzi : standardArrowLineIndex.symm z = (n, i) := standardArrowLineIndex.symm_apply_apply _
    refine ⟨true, z, ⟨pairIso (hX.isoZero) ?_⟩⟩
    simpa only [arrowLineObject, hzi, DerivedCategory.Q_obj_single_obj] using e

theorem twoLineObject_indecomposable (b : Bool) (z : ℤ) :
    Indecomposable (twoLineObject k b z) := by
  have h : Indecomposable (arrowLineObject k z) :=
    standardArrowStalk_indecomposable k (standardArrowLineIndex.symm z).1 (standardArrowLineIndex.symm z).2
  cases b
  · exact (productIndecomposable_iff _ _).mpr (Or.inl ⟨h, isZero_zero _⟩)
  · exact (productIndecomposable_iff _ _).mpr (Or.inr ⟨isZero_zero _, h⟩)

/-- Distinct positions on the two lines give distinct isomorphism classes. -/
theorem twoLineObject_eq_of_iso (b b' : Bool) (z w : ℤ)
    (e : twoLineObject k b z ≅ twoLineObject k b' w) : b = b' ∧ z = w := by
  have hn {X Y : Dₖ × Dₖ} (f : X ≅ Y) (hX : ¬IsZero X) : f.hom ≠ 0 := by
    intro hz
    apply hX
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← f.hom_inv_id, hz, zero_comp]
  have h := (twoLineObject_nonzeroHom_iff k b b' z w).mp
    ⟨e.hom, hn e (twoLineObject_indecomposable k b z).1⟩
  have h' := (twoLineObject_nonzeroHom_iff k b' b w z).mp
    ⟨e.inv, hn e.symm (twoLineObject_indecomposable k b' w).1⟩
  exact ⟨h.1, by omega⟩

open scoped ModuleCat.Algebra in
/-- Each successor map on a single line generates the Hom space by
precomposition with source endomorphisms. -/
theorem arrowLineObject_successor_factor (z : ℤ)
    (f : arrowLineObject k z ⟶ arrowLineObject k (z + 1)) (hf : f ≠ 0)
    (g : arrowLineObject k z ⟶ arrowLineObject k (z + 1)) :
    ∃ e : arrowLineObject k z ⟶ arrowLineObject k z, e ≫ f = g := by
  let a := standardArrowLineIndex.symm z
  let b := standardArrowLineIndex.symm (z + 1)
  have ha : -3 * a.1 + (a.2.val : ℤ) = z := standardArrowLineIndex.apply_symm_apply z
  have hb : -3 * b.1 + (b.2.val : ℤ) = z + 1 := standardArrowLineIndex.apply_symm_apply (z + 1)
  have hc : ∃ t : arrowLineObject k z ⟶ arrowLineObject k (z + 1), ∀ h, ∃ d : k, h = d • t :=
    standardArrowStalk_successor_cyclic k a.1 b.1 a.2 b.2 (by rw [ha, hb])
  obtain ⟨t, ht⟩ := hc
  obtain ⟨x, hx⟩ := ht f
  obtain ⟨y, hy⟩ := ht g
  have hx₀ : x ≠ 0 := by
    intro he
    exact hf (hx.trans (by rw [he, zero_smul]))
  refine ⟨(y / x) • 𝟙 _, ?_⟩
  rw [Linear.smul_comp, Category.id_comp, hx, smul_smul, div_mul_cancel₀ _ hx₀, ← hy]

/-- A nonzero endomorphism of a standard line object is an isomorphism. -/
theorem arrowLineObject_isIso_end (z : ℤ)
    (f : arrowLineObject k z ⟶ arrowLineObject k z) (hf : f ≠ 0) : IsIso f := by
  let a := standardArrowLineIndex.symm z
  let r := standardArrowStalk_endRingEquiv k a.1 a.2
  have hn : r.symm f ≠ 0 := fun h => hf (r.symm.injective (h.trans r.symm.map_zero.symm))
  exact (CategoryTheory.isUnit_iff_isIso f).mp
    (r.apply_symm_apply f ▸ (isUnit_iff_ne_zero.mpr hn).map r.toMonoidHom)

/-- Passing to the two-block product preserves the successor factorization. -/
theorem twoLineObject_successor_factor (b : Bool) (z : ℤ)
    (f : twoLineObject k b z ⟶ twoLineObject k b (z + 1)) (hf : f ≠ 0)
    (g : twoLineObject k b z ⟶ twoLineObject k b (z + 1)) :
    ∃ e : twoLineObject k b z ⟶ twoLineObject k b z, e ≫ f = g := by
  cases b
  · have hf₁ : f.1 ≠ 0 := fun h =>
      hf (Prod.ext h ((isZero_zero (ArrowDerived k)).eq_of_src _ _))
    obtain ⟨e, he⟩ := arrowLineObject_successor_factor k z f.1 hf₁ g.1
    exact ⟨(e, 0), Prod.ext he ((isZero_zero (ArrowDerived k)).eq_of_src _ _)⟩
  · have hf₂ : f.2 ≠ 0 := fun h =>
      hf (Prod.ext ((isZero_zero (ArrowDerived k)).eq_of_src _ _) h)
    obtain ⟨e, he⟩ := arrowLineObject_successor_factor k z f.2 hf₂ g.2
    exact ⟨(0, e), Prod.ext ((isZero_zero (ArrowDerived k)).eq_of_src _ _) he⟩

end TwoLines

section Transport

variable {C D : Type u} [Category.{v} C] [Category.{w} D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]

/-- Ordinary equivalences preserve indecomposability, since they preserve
zero morphisms and binary products. -/
theorem equivalence_preservesIndecomposable (e : C ≌ D) (X : C)
    (hX : Indecomposable X) : Indecomposable (e.functor.obj X) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact hX.1 ((e.inverse.map_isZero h).of_iso (e.unitIso.app X))
  · intro A B t
    let := preservesBinaryBiproducts_of_preservesBinaryProducts e.inverse
    let t' := e.unitIso.app X ≪≫ e.inverse.mapIso t ≪≫ e.inverse.mapBiprod A B
    rcases hX.2 _ _ t' with h | h
    · exact Or.inl ((e.functor.map_isZero h).of_iso (e.counitIso.app A).symm)
    · exact Or.inr ((e.functor.map_isZero h).of_iso (e.counitIso.app B).symm)

end Transport

section ProductRingGraph

variable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]

/-- Standard representatives in the derived category of the witness algebra. -/
noncomputable def witnessLineObject (b : Bool) (z : ℤ) :=
  (productModuleDerivedEquivalence (OneArrow k)).functor.obj (twoLineObject k b z)

theorem witnessLineObject_nonzeroHom_iff (b b' : Bool) (z w : ℤ) :
    (∃ f : witnessLineObject k b z ⟶ witnessLineObject k b' w, f ≠ 0) ↔
      b = b' ∧ (w = z ∨ w = z + 1) := by
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  rw [← twoLineObject_nonzeroHom_iff k b b' z w]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨F.preimage f, fun h => hf ?_⟩
    have hm : F.map (F.preimage f) = 0 := h ▸ F.map_zero _ _
    exact (F.map_preimage f).symm.trans hm
  · rintro ⟨f, hf⟩
    exact ⟨F.map f, fun h => hf (F.zero_of_map_zero f h)⟩

theorem witnessLineObject_indecomposable (b : Bool) (z : ℤ) :
    Indecomposable (witnessLineObject k b z) :=
  equivalence_preservesIndecomposable (productModuleDerivedEquivalence (OneArrow k))
    _ (twoLineObject_indecomposable k b z)

theorem witnessIndecomposable_isLineObject (X : DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k)))
    (hX : Indecomposable X) : ∃ b z, Nonempty (X ≅ witnessLineObject k b z) := by
  let e := productModuleDerivedEquivalence (OneArrow k)
  obtain ⟨b, z, ⟨t⟩⟩ := productArrowIndecomposable_isTwoLineObject k (e.inverse.obj X)
    (equivalence_preservesIndecomposable e.symm X hX)
  exact ⟨b, z, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso t⟩⟩

/-- The witness has exactly the indecomposables indexed by the two lines. -/
theorem witnessIndecomposable_iff (X : DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Indecomposable X ↔ ∃! a : Bool × ℤ, Nonempty (X ≅ witnessLineObject k a.1 a.2) := by
  constructor
  · intro h
    obtain ⟨b, z, ⟨e⟩⟩ := witnessIndecomposable_isLineObject k X h
    refine ⟨(b, z), ⟨e⟩, ?_⟩
    rintro ⟨b', z'⟩ ⟨f⟩
    let F := (productModuleDerivedEquivalence (OneArrow k)).functor
    have t : twoLineObject k b' z' ≅ twoLineObject k b z := F.preimageIso (f.symm ≪≫ e)
    have h := twoLineObject_eq_of_iso k b' b z' z t
    exact Prod.ext h.1 h.2
  · rintro ⟨⟨b, z⟩, ⟨e⟩, _⟩
    have h := witnessLineObject_indecomposable k b z
    exact ⟨fun hz => h.1 (hz.of_iso e.symm), fun A B t => h.2 A B (e.symm ≪≫ t)⟩

theorem witnessLineObject_isIso_end (b : Bool) (z : ℤ)
    (f : witnessLineObject k b z ⟶ witnessLineObject k b z) (hf : f ≠ 0) : IsIso f := by
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  let g := F.preimage f
  have hg : g ≠ 0 := fun h => hf (by
    have hm : F.map g = 0 := h ▸ F.map_zero _ _
    exact (F.map_preimage f).symm.trans hm)
  have hi : IsIso g := by
    apply (isIso_prod_iff _ _).mpr
    cases b
    · refine ⟨arrowLineObject_isIso_end k z g.1 (fun h => hg
        (Prod.ext h ((isZero_zero (ArrowDerived k)).eq_of_src _ _))), ?_⟩
      have hz : g.2 = 𝟙 (0 : ArrowDerived k) := (isZero_zero (ArrowDerived k)).eq_of_src _ _
      rw [hz]
      infer_instance
    · refine ⟨?_, arrowLineObject_isIso_end k z g.2 (fun h => hg
        (Prod.ext ((isZero_zero (ArrowDerived k)).eq_of_src _ _) h))⟩
      have hz : g.1 = 𝟙 (0 : ArrowDerived k) := (isZero_zero (ArrowDerived k)).eq_of_src _ _
      rw [hz]
      infer_instance
  have hm : IsIso (F.map g) := inferInstance
  rw [show F.map g = f from F.map_preimage f] at hm
  exact hm

/-- The nonzero successor morphisms in the witness have the same
factorization property under the product equivalence. -/
theorem witnessLineObject_successor_factor (b : Bool) (z : ℤ)
    (f : witnessLineObject k b z ⟶ witnessLineObject k b (z + 1)) (hf : f ≠ 0)
    (g : witnessLineObject k b z ⟶ witnessLineObject k b (z + 1)) :
    ∃ e : witnessLineObject k b z ⟶ witnessLineObject k b z, e ≫ f = g := by
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  change F.obj (twoLineObject k b z) ⟶ F.obj (twoLineObject k b (z + 1)) at f g
  have hf' : F.preimage f ≠ 0 := fun h => hf
    ((F.map_preimage f).symm.trans (h ▸ F.map_zero _ _))
  obtain ⟨e, he⟩ := twoLineObject_successor_factor k b z (F.preimage f) hf' (F.preimage g)
  refine ⟨F.map e, ?_⟩
  have h := F.congr_map he
  rw [F.map_comp, F.map_preimage, F.map_preimage] at h
  exact h

end ProductRingGraph

end MO314570

import «problems».«mo-314570».Scalars

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra ZeroObject

universe u

/-- The prime field lifted to the universe of the witness. -/
abbrev WitnessPrime := ULift.{u} (ZMod 2)

/-- The coefficient field of the two-block witness. -/
abbrev WitnessField := AlgebraicClosure WitnessPrime.{u}

instance : Algebra.IsIntegral (ZMod 2) WitnessField.{u} := by
  have : Module.Finite (ZMod 2) WitnessPrime.{u} :=
    Module.Finite.of_surjective (Algebra.linearMap (ZMod 2) WitnessPrime.{u})
      fun x => ⟨x.down, rfl⟩
  have := Algebra.IsIntegral.of_finite (ZMod 2) WitnessPrime.{u}
  exact Algebra.IsIntegral.trans (A := WitnessPrime.{u}) (B := WitnessField.{u})

abbrev WitnessAlgebra := OneArrow WitnessField.{u} × OneArrow WitnessField.{u}

variable (k : Type u) [Field k]

/-- Restricting scalars on the module of an arrow recovers the original
coefficient vector space of its two coordinates. -/
def arrowModuleCoefficientEquiv {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) :
    (arrowModule f : Type u) ≃ₗ[k] W × V :=
  { Equiv.refl (W × V) with
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => arrowAction_scalar f a x }

theorem arrowTargetSimple_isSimple : Simple (arrowTargetSimple k) := by
  apply simple_of_finrank_eq_one (k := k)
  rw [(arrowModuleCoefficientEquiv k (0 : PUnit.{u+1} →ₗ[k] k)).finrank_eq,
    Module.finrank_prod, Module.finrank_self, Module.finrank_eq_zero_of_subsingleton, add_zero]

theorem arrowSourceSimple_isSimple : Simple (arrowSourceSimple k) := by
  apply simple_of_finrank_eq_one (k := k)
  rw [(arrowModuleCoefficientEquiv k (0 : k →ₗ[k] PUnit.{u+1})).finrank_eq,
    Module.finrank_prod, Module.finrank_eq_zero_of_subsingleton, Module.finrank_self, zero_add]

theorem arrowIdentity_not_simple : ¬Simple (arrowIdentity k) := by
  intro h
  have : Mono (targetToIdentity k) := (arrowSimpleSequence_shortExact k).mono_f
  have hIso : IsIso (targetToIdentity k) :=
    isIso_of_mono_of_nonzero (targetToIdentity_ne_zero k)
  exact identityToSource_ne_zero k ((cancel_epi (targetToIdentity k)).mp (by
    simp [targetToSource_eq_zero]))

/-- The arrow algebra has precisely the two vertex simples. -/
theorem oneArrow_simple_classification (M : ModuleCat.{u} (OneArrow k)) [Simple M] :
    Nonempty (M ≅ arrowTargetSimple k) ∨ Nonempty (M ≅ arrowSourceSimple k) := by
  obtain ⟨i, T, ⟨e⟩⟩ := standardArrowModule_exists_summand k M (Simple.not_isZero M)
  let f : standardArrowModule k i ⟶ M := biprod.inl ≫ e.inv
  have hf : f ≠ 0 := by
    intro hz
    apply standardArrowModule_not_isZero k i
    apply (IsZero.iff_id_eq_zero _).mpr
    have := congrArg (fun g : standardArrowModule k i ⟶ M => g ≫ e.hom ≫ biprod.fst) hz
    simpa [f] using this
  have : IsIso f := isIso_of_mono_of_nonzero hf
  let t := (asIso f).symm
  fin_cases i
  · exact Or.inl ⟨t⟩
  · exact (arrowIdentity_not_simple k ((Simple.iff_of_iso t).mp inferInstance)).elim
  · exact Or.inr ⟨t⟩

section SimplePairs

variable {C D : Type u} [Category C] [Category D] [Preadditive C] [Preadditive D]

private theorem pair_mono_iff {X Y : C × D} (f : X ⟶ Y) :
    Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro hm
    constructor
    · constructor
      intro Z g h e
      have t := (cancel_mono f).mp (show
        ((g, 0) : (Z, X.2) ⟶ X) ≫ f = ((h, 0) : (Z, X.2) ⟶ X) ≫ f from Prod.ext e rfl)
      exact congrArg Prod.fst t
    · constructor
      intro Z g h e
      have t := (cancel_mono f).mp (show
        ((0, g) : (X.1, Z) ⟶ X) ≫ f = ((0, h) : (X.1, Z) ⟶ X) ≫ f from Prod.ext rfl e)
      exact congrArg Prod.snd t
  · rintro ⟨h₁, h₂⟩
    constructor
    intro Z g h e
    exact Prod.ext ((cancel_mono f.1).mp (congrArg Prod.fst e))
      ((cancel_mono f.2).mp (congrArg Prod.snd e))

private theorem zero_target_of_mono {X Y : C} (h : IsZero Y) (f : X ⟶ Y) [Mono f] :
    IsZero X := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono f).mp
  rw [Category.id_comp, zero_comp]
  exact h.eq_of_tgt _ _

private theorem simple_pair_zero_right (X : C) [Simple X] (Y : D) (hY : IsZero Y) :
    Simple ((X, Y) : C × D) := by
  constructor
  rintro ⟨U, V⟩ f hm
  obtain ⟨h₁, h₂⟩ := (pair_mono_iff f).mp hm
  have hV := zero_target_of_mono hY f.2
  have h₂' : IsIso f.2 := hV.isIso hY _
  rw [isIso_prod_iff, and_iff_left h₂', Simple.mono_isIso_iff_nonzero]
  constructor
  · exact fun h e => h (congrArg Prod.fst e)
  · exact fun h e => h (Prod.ext e (hY.eq_of_tgt _ _))

private theorem simple_pair_zero_left (X : C) (hX : IsZero X) (Y : D) [Simple Y] :
    Simple ((X, Y) : C × D) := by
  constructor
  rintro ⟨U, V⟩ f hm
  obtain ⟨h₁, h₂⟩ := (pair_mono_iff f).mp hm
  have hU := zero_target_of_mono hX f.1
  have h₁' : IsIso f.1 := hU.isIso hX _
  rw [isIso_prod_iff, and_iff_right h₁', Simple.mono_isIso_iff_nonzero]
  constructor
  · exact fun h e => h (congrArg Prod.snd e)
  · exact fun h e => h (Prod.ext (hX.eq_of_tgt _ _) e)

variable [HasZeroObject C] [HasZeroObject D]

private theorem simple_pair_cases (X : C) (Y : D) [Simple ((X, Y) : C × D)] :
    (Simple X ∧ IsZero Y) ∨ (IsZero X ∧ Simple Y) := by
  let l : ((X, (0 : D)) : C × D) ⟶ (X, Y) := (𝟙 X, 0)
  let r : (((0 : C), Y) : C × D) ⟶ (X, Y) := (0, 𝟙 Y)
  have hMono0 {E : Type u} [Category E] [HasZeroMorphisms E] {A B : E}
      (h : IsZero A) (f : A ⟶ B) : Mono f := ⟨fun _ _ _ => h.eq_of_tgt _ _⟩
  have : Mono l := (pair_mono_iff l).mpr ⟨inferInstanceAs (Mono (𝟙 X)), hMono0 (isZero_zero D) _⟩
  have : Mono r := (pair_mono_iff r).mpr ⟨hMono0 (isZero_zero C) _, inferInstanceAs (Mono (𝟙 Y))⟩
  by_cases hx : IsZero X
  · have hy : ¬IsZero Y := fun hz =>
      Simple.not_isZero ((X, Y) : C × D) ((productIsZero_iff _).mpr ⟨hx, hz⟩)
    have hs : IsIso r := isIso_of_mono_of_nonzero (fun e =>
      hy ((IsZero.iff_id_eq_zero _).mpr (congrArg Prod.snd e)))
    have : Simple (((0 : C), Y) : C × D) := Simple.of_iso (asIso r)
    refine Or.inr ⟨hx, ⟨fun {Z} g hm => ?_⟩⟩
    let f : (((0 : C), Z) : C × D) ⟶ (0, Y) := (𝟙 (0 : C), g)
    have : Mono f := (pair_mono_iff f).mpr ⟨inferInstanceAs (Mono (𝟙 (0 : C))), hm⟩
    have h := Simple.mono_isIso_iff_nonzero f
    rw [isIso_prod_iff, and_iff_right (inferInstanceAs (IsIso (𝟙 (0 : C))))] at h
    exact h.trans ⟨fun hn e => hn (Prod.ext ((isZero_zero C).eq_of_src _ _) e),
      fun hn e => hn (congrArg Prod.snd e)⟩
  · have hs : IsIso l := isIso_of_mono_of_nonzero (fun e =>
      hx ((IsZero.iff_id_eq_zero _).mpr (congrArg Prod.fst e)))
    have hy : IsZero Y := (isZero_zero D).of_iso
      ((CategoryTheory.Prod.snd C D).mapIso (asIso l)).symm
    have : Simple ((X, (0 : D)) : C × D) := Simple.of_iso (asIso l)
    refine Or.inl ⟨⟨fun {Z} g hm => ?_⟩, hy⟩
    let f : ((Z, (0 : D)) : C × D) ⟶ (X, 0) := (g, 𝟙 (0 : D))
    have : Mono f := (pair_mono_iff f).mpr ⟨hm, inferInstanceAs (Mono (𝟙 (0 : D)))⟩
    have h := Simple.mono_isIso_iff_nonzero f
    rw [isIso_prod_iff, and_iff_left (inferInstanceAs (IsIso (𝟙 (0 : D))))] at h
    exact h.trans ⟨fun hn e => hn (Prod.ext e ((isZero_zero D).eq_of_src _ _)),
      fun hn e => hn (congrArg Prod.fst e)⟩

end SimplePairs

private abbrev ArrowModules (k : Type u) [Field k] := ModuleCat.{u} (OneArrow k)

local notation "Mₖ" => ArrowModules k

/-- The two vertex simples of one triangular block. -/
abbrev arrowVertex (s : Bool) : Mₖ :=
  if s then arrowSourceSimple k else arrowTargetSimple k

theorem arrowVertex_simple (s : Bool) : Simple (arrowVertex k s) := by
  cases s
  · exact arrowTargetSimple_isSimple k
  · exact arrowSourceSimple_isSimple k

theorem arrowVertex_eq_of_iso {s t : Bool} (e : arrowVertex k s ≅ arrowVertex k t) : s = t := by
  cases s <;> cases t
  · rfl
  · change arrowTargetSimple k ≅ arrowSourceSimple k at e
    have h : 𝟙 (arrowTargetSimple k) = 0 := by
      rw [← e.hom_inv_id, targetToSource_eq_zero k e.hom, zero_comp]
    exact (standardArrowModule_not_isZero k 0 ((IsZero.iff_id_eq_zero _).mpr h)).elim
  · change arrowSourceSimple k ≅ arrowTargetSimple k at e
    have h : 𝟙 (arrowSourceSimple k) = 0 := by
      rw [← e.hom_inv_id, sourceToTarget_eq_zero k e.hom, zero_comp]
    exact (standardArrowModule_not_isZero k 2 ((IsZero.iff_id_eq_zero _).mpr h)).elim
  · rfl

private noncomputable abbrev supportedPair (X : Mₖ) (b : Bool) : Mₖ × Mₖ :=
  if b then (0, X) else (X, 0)

private theorem supportedPair_iso {X Y : Mₖ} {b c : Bool} (h : ¬IsZero X)
    (i : supportedPair k X b ≅ supportedPair k Y c) :
    b = c ∧ Nonempty (X ≅ Y) := by
  let l := (CategoryTheory.Prod.fst Mₖ Mₖ).mapIso i
  let m := (CategoryTheory.Prod.snd Mₖ Mₖ).mapIso i
  cases b <;> cases c
  · exact ⟨rfl, ⟨l⟩⟩
  · exact (h ((isZero_zero Mₖ).of_iso l)).elim
  · exact (h ((isZero_zero Mₖ).of_iso m)).elim
  · exact ⟨rfl, ⟨m⟩⟩

noncomputable abbrev pairVertex (q : Bool × Bool) : Mₖ × Mₖ :=
  supportedPair k (arrowVertex k q.2) q.1

/-- The four vertex modules of the two-block witness. -/
noncomputable def witnessVertex (q : Bool × Bool) : ModuleCat.{u} (OneArrow k × OneArrow k) :=
  (productModuleEquivalence (OneArrow k)).functor.obj (pairVertex k q)

theorem witnessVertex_simple (q : Bool × Bool) : Simple (witnessVertex k q) := by
  obtain ⟨b, s⟩ := q
  have : Simple (arrowVertex k s) := arrowVertex_simple k s
  apply (simple_obj_iff (productModuleEquivalence (OneArrow k)).functor _).mpr
  cases b
  · exact simple_pair_zero_right _ _ (isZero_zero Mₖ)
  · exact simple_pair_zero_left _ (isZero_zero Mₖ) _

theorem witnessVertex_eq_of_iso {q r : Bool × Bool}
    (e : witnessVertex k q ≅ witnessVertex k r) : q = r := by
  let F := (productModuleEquivalence (OneArrow k)).functor
  let i : pairVertex k q ≅ pairVertex k r := F.preimageIso e
  have h (s : Bool) : ¬IsZero (arrowVertex k s) := by
    have := arrowVertex_simple k s
    exact Simple.not_isZero _
  obtain ⟨hb, ⟨t⟩⟩ := supportedPair_iso k (h q.2) i
  exact Prod.ext hb (arrowVertex_eq_of_iso k t)

/-- Every simple module of the product is one of its four vertex modules. -/
theorem witnessVertex_exhaustive (M : ModuleCat.{u} (OneArrow k × OneArrow k)) [Simple M] :
    ∃ q, Nonempty (M ≅ witnessVertex k q) := by
  let e := productModuleEquivalence.{u,u} (OneArrow k)
  let X := e.inverse.obj M
  have : Simple ((X.1, X.2) : Mₖ × Mₖ) := simple_obj e.inverse M
  have classify (Y : Mₖ) [Simple Y] : ∃ s, Nonempty (Y ≅ arrowVertex k s) := by
    rcases oneArrow_simple_classification k Y with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  rcases simple_pair_cases X.1 X.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨s, ⟨t⟩⟩ := classify X.1
    exact ⟨(false, s), ⟨(e.counitIso.app M).symm ≪≫
      e.functor.mapIso (pairIso t (h₂.isoZero))⟩⟩
  · obtain ⟨s, ⟨t⟩⟩ := classify X.2
    exact ⟨(true, s), ⟨(e.counitIso.app M).symm ≪≫
      e.functor.mapIso (pairIso (h₁.isoZero) t)⟩⟩

/-- The two columns of the regular module are the target simple and
the identity arrow. -/
noncomputable def oneArrowRegularColumns :
    ModuleCat.of (OneArrow k) (OneArrow k) ≅ arrowTargetSimple k ⊞ arrowIdentity k := by
  let R := OneArrow k
  let T := arrowTargetSimple k
  let I := arrowIdentity k
  let cols (x : R) : T × I :=
    ((x.val 0 0, PUnit.unit), (x.val 0 1, x.val 1 1))
  let mat (y : T × I) : R := by
    let M : Matrix (Fin 2) (Fin 2) k := !![y.1.1, y.2.1; 0, y.2.2]
    refine ⟨M, Matrix.mem_blockTriangularSubalgebra.mpr ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [M]
  let e : R ≃ₗ[R] T × I :=
    { toFun := cols
      invFun := mat
      left_inv := fun x => by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact (oneArrow_lower_left_zero k x).symm
        · rfl
      right_inv := fun y => by
        apply Prod.ext
        · exact Prod.ext rfl (Subsingleton.elim _ _)
        · rfl
      map_add' := fun x y => by
        apply Prod.ext
        · exact Prod.ext rfl (Subsingleton.elim _ _)
        · rfl
      map_smul' := fun x y => by
        apply Prod.ext
        · apply Prod.ext
          · change (x.val * y.val) 0 0 = (arrowAction _ x (cols y).1).1
            simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero, arrowAction, cols]
          · exact Subsingleton.elim _ _
        · apply Prod.ext
          · change (x.val * y.val) 0 1 = (arrowAction _ x (cols y).2).1
            simp [Matrix.mul_apply, Fin.sum_univ_two, arrowAction, cols]
          · change (x.val * y.val) 1 1 = (arrowAction _ x (cols y).2).2
            simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero, arrowAction, cols] }
  exact e.toModuleIso ≪≫ (ModuleCat.biprodIsoProd T I).symm

private noncomputable def boolBiprodIso {C : Type u} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] (X : Bool → C) : X false ⊞ X true ≅ ⨁ X := by
  let e : Bool ≃ WalkingPair :=
    { toFun := fun b => if b then .right else .left
      invFun := fun j => WalkingPair.casesOn j false true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun j => by cases j <;> rfl }
  let B := BinaryBiproduct.bicone (X false) (X true)
  let h := B.toBiconeIsBilimit.symm (BinaryBiproduct.isBilimit (X false) (X true))
  have t (b : Bool) : pairFunction (X false) (X true) (e b) ≅ X b := by
    cases b <;> exact Iso.refl _
  exact biproduct.uniqueUpToIso _ h ≪≫ (biproduct.whiskerEquiv e t).symm

private abbrev projectiveIndex (s : Bool) : Fin 3 := if s then 1 else 0

private abbrev arrowColumn (s : Bool) : Mₖ := standardArrowModule k (projectiveIndex s)

private theorem arrowColumn_not_zero (s : Bool) : ¬IsZero (arrowColumn k s) :=
  standardArrowModule_not_isZero k (projectiveIndex s)

private noncomputable abbrev columnPair (q : Bool × Bool) : Mₖ × Mₖ :=
  supportedPair k (arrowColumn k q.1) q.2

/-- The four columns of the regular module of the product. -/
noncomputable def witnessColumn (q : Bool × Bool) : ModuleCat.{u} (OneArrow k × OneArrow k) :=
  (productModuleEquivalence (OneArrow k)).functor.obj (columnPair k q)

theorem witnessColumn_indec (q : Bool × Bool) : Indecomposable (witnessColumn k q) := by
  obtain ⟨s, b⟩ := q
  let F := productModuleEquivalence.{u,u} (OneArrow k)
  apply equivalence_preservesIndecomposable F
  have h : Indecomposable (arrowColumn k s) :=
    indecomposable_of_fieldEnd (standardArrowModule_endRingEquiv k (projectiveIndex s))
  cases b
  · exact (productIndecomposable_iff _ _).mpr (Or.inl ⟨h, isZero_zero Mₖ⟩)
  · exact (productIndecomposable_iff _ _).mpr (Or.inr ⟨isZero_zero Mₖ, h⟩)

theorem witnessColumn_eq_of_iso {q r : Bool × Bool}
    (e : witnessColumn k q ≅ witnessColumn k r) : q = r := by
  let F := (productModuleEquivalence (OneArrow k)).functor
  let i : columnPair k q ≅ columnPair k r := F.preimageIso e
  obtain ⟨hb, ⟨t⟩⟩ := supportedPair_iso k (arrowColumn_not_zero k q.1) i
  have h := standardArrowModule_eq_of_iso k (projectiveIndex q.1) (projectiveIndex r.1) t
  have hi : Function.Injective projectiveIndex := by
    intro a b hab
    cases a <;> cases b <;> simp_all [projectiveIndex]
  exact Prod.ext (hi h) hb

noncomputable def witnessRegularColumns :
    ModuleCat.of (OneArrow k × OneArrow k) (OneArrow k × OneArrow k) ≅ ∐ witnessColumn k := by
  let R := OneArrow k
  let M := ModuleCat.of R R
  let F := (productModuleEquivalence.{u,u} R).functor
  have : F.Additive := combineModulesFunctor_additive R
  have : HasFiniteProducts (Mₖ × Mₖ) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  have : HasFiniteBiproducts (Mₖ × Mₖ) := HasFiniteBiproducts.of_hasFiniteProducts
  let B (s b : Bool) : Mₖ × Mₖ := columnPair k (s, b)
  let e (s : Bool) : ((arrowColumn k s, arrowColumn k s) : Mₖ × Mₖ) ≅ ⨁ B s :=
    pairIso (isoBiprodZero (isZero_zero Mₖ)) (isoZeroBiprod (isZero_zero Mₖ)) ≪≫
      productBiprodIso (B s false) (B s true) ≪≫ boolBiprodIso (B s)
  let A (s : Bool) : Mₖ × Mₖ := (arrowColumn k s, arrowColumn k s)
  let f : ((M, M) : Mₖ × Mₖ) ≅ ⨁ columnPair k :=
    pairIso (oneArrowRegularColumns k) (oneArrowRegularColumns k) ≪≫
      productBiprodIso (A false) (A true) ≪≫ boolBiprodIso A ≪≫
      biproduct.mapIso e ≪≫ biproductBiproductIso (fun _ : Bool => Bool) B ≪≫
      biproduct.whiskerEquiv
        (f := fun p : Σ _ : Bool, Bool => B p.1 p.2) (g := columnPair k)
        (Equiv.sigmaEquivProd Bool Bool) (fun _ => Iso.refl _)
  let h : ModuleCat.of (R × R) (R × R) ≅ F.obj (M, M) :=
    (show (R × R) ≃ₗ[R × R] (F.obj (M, M)) from
      { Equiv.refl (R × R) with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).toModuleIso
  exact h ≪≫ F.mapIso f ≪≫ F.mapBiproduct (columnPair k) ≪≫ biproduct.isoCoproduct _

end MO314570

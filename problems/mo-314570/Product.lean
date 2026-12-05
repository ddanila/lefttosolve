import Mathlib

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v

instance productCategoryPreadditive (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f g h := by
    apply Prod.ext
    · exact Preadditive.add_comp _ _ _ f.1 g.1 h.1
    · exact Preadditive.add_comp _ _ _ f.2 g.2 h.2
  comp_add _ _ _ f g h := by
    apply Prod.ext
    · exact Preadditive.comp_add _ _ _ f.1 g.1 h.1
    · exact Preadditive.comp_add _ _ _ f.2 g.2 h.2

instance productCategoryFstAdditive (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] : (CategoryTheory.Prod.fst C D).Additive where
  map_add := by intros; rfl

instance productCategorySndAdditive (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] : (CategoryTheory.Prod.snd C D).Additive where
  map_add := by intros; rfl

variable {R : Type u} [Ring R]

/-- Combine two modules by letting the two coordinates of the product
ring act on their respective factors. -/
def combineModules (X Y : ModuleCat.{v} R) : ModuleCat.{v} (R × R) :=
  letI : Module (R × R) X := Module.compHom X (RingHom.fst R R)
  letI : Module (R × R) Y := Module.compHom Y (RingHom.snd R R)
  ModuleCat.of (R × R) (X × Y)

@[simp]
theorem combineModules_smul (X Y : ModuleCat.{v} R) (a : R × R) (x : combineModules X Y) :
    a • x = (a.1 • x.1, a.2 • x.2) := rfl

/-- Coordinatewise assembly of module homomorphisms. -/
def combineModuleHom {X Y X' Y' : ModuleCat.{v} R} (f : X ⟶ X') (g : Y ⟶ Y') :
    combineModules X Y ⟶ combineModules X' Y' :=
  ConcreteCategory.ofHom (C := ModuleCat (R × R))
    (X := combineModules X Y) (Y := combineModules X' Y')
    { toFun := fun x => (f x.1, g x.2)
      map_add' := fun x y => Prod.ext (f.hom.map_add x.1 y.1) (g.hom.map_add x.2 y.2)
      map_smul' := fun a x => Prod.ext (f.hom.map_smul a.1 x.1) (g.hom.map_smul a.2 x.2) }

/-- Assemble a pair of modules into a module over the product algebra. -/
def combineModulesFunctor (R : Type u) [Ring R] :
    ModuleCat.{v} R × ModuleCat.{v} R ⥤ ModuleCat.{v} (R × R) where
  obj X := combineModules X.1 X.2
  map f := combineModuleHom f.1 f.2
  map_id X := by apply ModuleCat.hom_ext; ext x; rfl
  map_comp f g := by apply ModuleCat.hom_ext; ext x; rfl

instance combineModulesFunctor_additive (R : Type u) [Ring R] :
    (combineModulesFunctor.{u,v} R).Additive where
  map_add := by intros; apply ModuleCat.hom_ext; ext x; rfl

/-- Product-ring linear maps between the assembled modules have no
cross terms, since they commute with the central idempotents. -/
def combineModulesFullyFaithful (R : Type u) [Ring R] :
    (combineModulesFunctor.{u,v} R).FullyFaithful where
  preimage {X Y} f :=
    (ModuleCat.ofHom
      { toFun := fun x => (f (x, 0)).1
        map_add' := by
          intro x y
          have h := f.hom.map_add ((x, 0) : combineModules X.1 X.2) (y, 0)
          change f (x + y, 0 + 0) = f (x, 0) + f (y, 0) at h
          rw [zero_add] at h
          exact congrArg Prod.fst h
        map_smul' := by
          intro a x
          have h := f.hom.map_smul (a, a) ((x, 0) : combineModules X.1 X.2)
          change f (a • x, a • (0 : X.2)) = (a • (f (x, 0)).1, a • (f (x, 0)).2) at h
          rw [smul_zero] at h
          exact congrArg Prod.fst h },
      ModuleCat.ofHom
      { toFun := fun x => (f (0, x)).2
        map_add' := by
          intro x y
          have h := f.hom.map_add ((0, x) : combineModules X.1 X.2) (0, y)
          change f (0 + 0, x + y) = f (0, x) + f (0, y) at h
          rw [zero_add] at h
          exact congrArg Prod.snd h
        map_smul' := by
          intro a x
          have h := f.hom.map_smul (a, a) ((0, x) : combineModules X.1 X.2)
          change f (a • (0 : X.1), a • x) = (a • (f (0, x)).1, a • (f (0, x)).2) at h
          rw [smul_zero] at h
          exact congrArg Prod.snd h })
  map_preimage {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change ((f (x, 0)).1, (f (0, y)).2) = f (x, y)
    have h₁ := f.hom.map_smul (1, 0) ((x, 0) : combineModules X.1 X.2)
    change f ((1 : R) • x, (0 : R) • (0 : X.2)) =
      ((1 : R) • (f (x, 0)).1, (0 : R) • (f (x, 0)).2) at h₁
    simp only [one_smul, zero_smul] at h₁
    have h₂ := f.hom.map_smul (0, 1) ((0, y) : combineModules X.1 X.2)
    change f ((0 : R) • (0 : X.1), (1 : R) • y) =
      ((0 : R) • (f (0, y)).1, (1 : R) • (f (0, y)).2) at h₂
    simp only [one_smul, zero_smul] at h₂
    have h := f.hom.map_add ((x, 0) : combineModules X.1 X.2) (0, y)
    change f (x + 0, 0 + y) = f (x, 0) + f (0, y) at h
    rw [add_zero, zero_add] at h
    have hz₁ : (f (x, 0)).2 = 0 := congrArg Prod.snd h₁
    have hz₂ : (f (0, y)).1 = 0 := congrArg Prod.fst h₂
    apply Prod.ext
    · exact (add_zero _).symm.trans
        ((congrArg (fun z : Y.1 => (f (x, 0)).1 + z) hz₂.symm).trans
          (congrArg Prod.fst h).symm)
    · exact (zero_add _).symm.trans
        ((congrArg (fun z : Y.2 => z + (f (0, y)).2) hz₁.symm).trans
          (congrArg Prod.snd h).symm)
  preimage_map f := by
    apply Prod.ext <;> apply ModuleCat.hom_ext <;> ext x <;> rfl

/-- Restrict a module over the product ring along the diagonal. -/
abbrev diagonalModule (M : ModuleCat.{v} (R × R)) : ModuleCat.{v} R :=
  letI : Module R M := Module.compHom M ((RingHom.id R).prod (RingHom.id R))
  ModuleCat.of R M

/-- Multiplication by a central element is linear over the diagonal ring. -/
def centralAction (M : ModuleCat.{v} (R × R)) (e : R × R)
    (he : ∀ a : R, e * (a, a) = (a, a) * e) :
    diagonalModule M →ₗ[R] diagonalModule M where
  toFun x := e • (x : M)
  map_add' x y := smul_add e (x : M) (y : M)
  map_smul' a x := by
    change e • ((a, a) • (x : M)) = (a, a) • (e • (x : M))
    rw [← mul_smul, he, mul_smul]

abbrev leftPart (M : ModuleCat.{v} (R × R)) : Submodule R (diagonalModule M) :=
  LinearMap.range (centralAction M (1, 0) (fun a => by ext <;> simp))

abbrev rightPart (M : ModuleCat.{v} (R × R)) : Submodule R (diagonalModule M) :=
  LinearMap.range (centralAction M (0, 1) (fun a => by ext <;> simp))

theorem leftPart_fixed (M : ModuleCat.{v} (R × R)) (x : leftPart M) :
    ((1, 0) : R × R) • (x.val : M) = x.val := by
  obtain ⟨y, hy⟩ := x.property
  change ((1, 0) : R × R) • (y : M) = x.val at hy
  rw [← hy, ← mul_smul]
  congr 1
  ext <;> simp

theorem rightPart_fixed (M : ModuleCat.{v} (R × R)) (x : rightPart M) :
    ((0, 1) : R × R) • (x.val : M) = x.val := by
  obtain ⟨y, hy⟩ := x.property
  change ((0, 1) : R × R) • (y : M) = x.val at hy
  rw [← hy, ← mul_smul]
  congr 1
  ext <;> simp

/-- The images of the central idempotents give back the original module
under the coordinatewise action. -/
noncomputable def centralPartsIso (M : ModuleCat.{v} (R × R)) :
    combineModules (ModuleCat.of R (leftPart M)) (ModuleCat.of R (rightPart M)) ≅ M := by
  let L := ModuleCat.of R (leftPart M)
  let N := ModuleCat.of R (rightPart M)
  let e₁ : R × R := (1, 0)
  let e₂ : R × R := (0, 1)
  have h₁ (x : L) : e₁ • (x.val : M) = x.val := leftPart_fixed M x
  have h₂ (x : N) : e₂ • (x.val : M) = x.val := rightPart_fixed M x
  have h₁₂ (x : N) : e₁ • (x.val : M) = 0 := by
    calc
      e₁ • (x.val : M) = e₁ • (e₂ • (x.val : M)) := by rw [h₂]
      _ = 0 := by rw [← mul_smul, show e₁ * e₂ = 0 by ext <;> simp [e₁, e₂], zero_smul]
  have h₂₁ (x : L) : e₂ • (x.val : M) = 0 := by
    calc
      e₂ • (x.val : M) = e₂ • (e₁ • (x.val : M)) := by rw [h₁]
      _ = 0 := by rw [← mul_smul, show e₂ * e₁ = 0 by ext <;> simp [e₁, e₂], zero_smul]
  let e : combineModules L N ≃ₗ[R × R] M :=
    { toFun := fun x => (x.1.val : M) + x.2.val
      invFun := fun x => (⟨e₁ • x, ⟨x, rfl⟩⟩, ⟨e₂ • x, ⟨x, rfl⟩⟩)
      left_inv := by
        intro x
        apply Prod.ext <;> apply Subtype.ext
        · change e₁ • ((x.1.val : M) + x.2.val) = x.1.val
          rw [smul_add, h₁, h₁₂, add_zero]
        · change e₂ • ((x.1.val : M) + x.2.val) = x.2.val
          rw [smul_add, h₂₁, h₂, zero_add]
      right_inv := by
        intro x
        change e₁ • x + e₂ • x = x
        rw [← add_smul, show e₁ + e₂ = 1 by ext <;> simp [e₁, e₂], one_smul]
      map_add' := by
        intro x y
        change ((x.1.val : M) + y.1.val) + (x.2.val + y.2.val) =
          (x.1.val + x.2.val) + (y.1.val + y.2.val)
        ac_rfl
      map_smul' := by
        intro a x
        change (a.1, a.1) • (x.1.val : M) + (a.2, a.2) • (x.2.val : M) =
          a • ((x.1.val : M) + x.2.val)
        rw [smul_add]
        congr 1
        · calc
            (a.1, a.1) • (x.1.val : M) = (a.1, a.1) • (e₁ • (x.1.val : M)) := by rw [h₁]
            _ = a • (e₁ • (x.1.val : M)) := by
              rw [← mul_smul, ← mul_smul]
              congr 1
              ext <;> simp [e₁]
            _ = a • (x.1.val : M) := by rw [h₁]
        · calc
            (a.2, a.2) • (x.2.val : M) = (a.2, a.2) • (e₂ • (x.2.val : M)) := by rw [h₂]
            _ = a • (e₂ • (x.2.val : M)) := by
              rw [← mul_smul, ← mul_smul]
              congr 1
              ext <;> simp [e₂]
            _ = a • (x.2.val : M) := by rw [h₂] }
  exact e.toModuleIso

instance combineModulesFunctor_essSurj (R : Type u) [Ring R] :
    (combineModulesFunctor.{u,v} R).EssSurj where
  mem_essImage M := ⟨(ModuleCat.of R (leftPart M), ModuleCat.of R (rightPart M)), ⟨centralPartsIso M⟩⟩

/-- Modules over the product algebra are pairs of modules over one block. -/
noncomputable def productModuleEquivalence (R : Type u) [Ring R] :
    ModuleCat.{v} R × ModuleCat.{v} R ≌ ModuleCat.{v} (R × R) := by
  let F := combineModulesFunctor.{u,v} R
  let h := combineModulesFullyFaithful.{u,v} R
  letI : F.IsEquivalence := { faithful := h.faithful, full := h.full }
  exact F.asEquivalence

section ProductComplexes

variable (C D : Type u) [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

/-- Pair the terms and differentials of two cochain complexes. -/
def pairCochainComplex : CochainComplex C ℤ × CochainComplex D ℤ ⥤
    CochainComplex (C × D) ℤ where
  obj K :=
    { X := fun n => (K.1.X n, K.2.X n)
      d := fun n m => (K.1.d n m, K.2.d n m)
      shape := fun n m h => Prod.ext (K.1.shape n m h) (K.2.shape n m h)
      d_comp_d' := fun n m l _ _ => Prod.ext (K.1.d_comp_d n m l) (K.2.d_comp_d n m l) }
  map f :=
    { f := fun n => (f.1.f n, f.2.f n)
      comm' := fun n m h => Prod.ext (f.1.comm' n m h) (f.2.comm' n m h) }
  map_id _ := by ext n <;> rfl
  map_comp _ _ := by ext n <;> rfl

/-- A complex in a product category is a pair of complexes. -/
def cochainComplexProductEquivalence :
    CochainComplex C ℤ × CochainComplex D ℤ ≌ CochainComplex (C × D) ℤ where
  functor := pairCochainComplex C D
  inverse := ((CategoryTheory.Prod.fst C D).mapHomologicalComplex (.up ℤ)).prod'
    ((CategoryTheory.Prod.snd C D).mapHomologicalComplex (.up ℤ))
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by change (pairCochainComplex C D).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _; simp

end ProductComplexes

/-- At the level of cochain complexes, the product-ring equivalence
acts degreewise on the pair of component complexes. -/
noncomputable def productModuleComplexEquivalence (R : Type u) [Ring R] :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ≌
      CochainComplex (ModuleCat.{v} (R × R)) ℤ := by
  let e := productModuleEquivalence.{u,v} R
  letI : e.functor.Additive := combineModulesFunctor_additive R
  exact (cochainComplexProductEquivalence _ _).trans (e.mapHomologicalComplex (.up ℤ))

section ProductProjections

open scoped ZeroObject

variable (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [HasZeroObject D]

/-- Insert the zero object in the second coordinate. -/
noncomputable def insertLeft : C ⥤ C × D :=
  (𝟭 C).prod' ((Functor.const C).obj (0 : D))

noncomputable def insertLeftAdjFst : insertLeft C D ⊣ CategoryTheory.Prod.fst C D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := Prod.fst
          invFun := fun f => (f, 0)
          left_inv := fun f => Prod.ext rfl ((isZero_zero D).eq_of_src _ _)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply Prod.ext
        · rfl
        · change (0 : (0 : D) ⟶ Y.2) = _
          exact (isZero_zero D).eq_of_src _ _
      homEquiv_naturality_right := by intros; rfl }

noncomputable def fstAdjInsertLeft : CategoryTheory.Prod.fst C D ⊣ insertLeft C D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => (f, 0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun f => Prod.ext rfl ((isZero_zero D).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply Prod.ext
        · rfl
        · change (0 : X.2 ⟶ (0 : D)) = _
          exact (isZero_zero D).eq_of_tgt _ _ }

instance productFstPreservesFiniteLimits : PreservesFiniteLimits (CategoryTheory.Prod.fst C D) := by
  let := (insertLeftAdjFst C D).rightAdjoint_preservesLimits
  infer_instance

instance productFstPreservesFiniteColimits : PreservesFiniteColimits (CategoryTheory.Prod.fst C D) := by
  let := (fstAdjInsertLeft C D).leftAdjoint_preservesColimits
  infer_instance

end ProductProjections

section SecondProjection

variable (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [HasZeroObject C]

instance productSndPreservesFiniteLimits : PreservesFiniteLimits (CategoryTheory.Prod.snd C D) := by
  change PreservesFiniteLimits ((CategoryTheory.Prod.braiding C D).functor ⋙ CategoryTheory.Prod.fst D C)
  infer_instance

instance productSndPreservesFiniteColimits : PreservesFiniteColimits (CategoryTheory.Prod.snd C D) := by
  change PreservesFiniteColimits ((CategoryTheory.Prod.braiding C D).functor ⋙ CategoryTheory.Prod.fst D C)
  infer_instance

end SecondProjection

section ProductQuasiIso

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] [CategoryWithHomology (C × D)]

private theorem shortComplex_quasiIso_map_iff_isIso
    {E F : Type u} [Category.{v} E] [Category.{v} F] [Preadditive E] [Preadditive F]
    [CategoryWithHomology E] [CategoryWithHomology F]
    (G : E ⥤ F) [G.Additive] [G.PreservesHomology]
    {S T : ShortComplex E} (g : S ⟶ T) :
    ShortComplex.QuasiIso (G.mapShortComplex.map g) ↔ IsIso (G.map (ShortComplex.homologyMap g)) :=
  (ShortComplex.quasiIso_iff _).trans (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso G) g)

/-- Quasi-isomorphisms in a product category are detected by the two projections. -/
theorem productQuasiIso_iff {K L : CochainComplex (C × D) ℤ} (f : K ⟶ L) :
    QuasiIso f ↔
      QuasiIso (((CategoryTheory.Prod.fst C D).mapHomologicalComplex (.up ℤ)).map f) ∧
      QuasiIso (((CategoryTheory.Prod.snd C D).mapHomologicalComplex (.up ℤ)).map f) := by
  let G := CategoryTheory.Prod.fst C D
  let H := CategoryTheory.Prod.snd C D
  rw [quasiIso_iff, quasiIso_iff, quasiIso_iff, ← forall_and]
  apply forall_congr'
  intro n
  simp only [quasiIsoAt_iff]
  let g := (HomologicalComplex.shortComplexFunctor (C × D) (ComplexShape.up ℤ) n).map f
  change ShortComplex.QuasiIso g ↔
    ShortComplex.QuasiIso (G.mapShortComplex.map g) ∧ ShortComplex.QuasiIso (H.mapShortComplex.map g)
  rw [ShortComplex.quasiIso_iff, shortComplex_quasiIso_map_iff_isIso G,
    shortComplex_quasiIso_map_iff_isIso H]
  exact isIso_prod_iff C D

end ProductQuasiIso

/-- The abelian structure on pairs of modules agrees with the
coordinatewise preadditive structure. -/
noncomputable instance productModuleAbelian (R : Type u) [Ring R] :
    Abelian (ModuleCat.{v} R × ModuleCat.{v} R) := by
  let e := productModuleEquivalence.{u,v} R
  letI : HasFiniteProducts (ModuleCat.{v} R × ModuleCat.{v} R) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI : e.functor.Additive := combineModulesFunctor_additive R
  exact CategoryTheory.abelianOfEquivalence e.functor

/-- The degreewise equivalence of complexes matches the two quasi-isomorphism predicates. -/
theorem productModuleComplexQuasiIso_iff (R : Type u) [Ring R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ L) :
    QuasiIso ((productModuleComplexEquivalence R).functor.map f) ↔
      QuasiIso f.1 ∧ QuasiIso f.2 := by
  let G := (productModuleEquivalence.{u,v} R).functor
  let : G.Additive := combineModulesFunctor_additive R
  let g := (pairCochainComplex (ModuleCat.{v} R) (ModuleCat.{v} R)).map f
  change QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map g) ↔ _
  rw [HomologicalComplex.quasiIso_map_iff_of_preservesHomology, productQuasiIso_iff]
  rfl

/-- The unbounded derived category of the product ring is the
product of the two unbounded derived categories. -/
noncomputable def productModuleDerivedEquivalence (R : Type u) [Ring R]
    [HasDerivedCategory (ModuleCat.{v} R)]
    [HasDerivedCategory (ModuleCat.{v} (R × R))] :
    DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ≌
      DerivedCategory (ModuleCat.{v} (R × R)) := by
  let c := ComplexShape.up ℤ
  let W := HomologicalComplex.quasiIso (ModuleCat.{v} R) c
  let V := HomologicalComplex.quasiIso (ModuleCat.{v} (R × R)) c
  let E := productModuleComplexEquivalence.{u,v} R
  have hW : V.inverseImage E.functor = W.prod W := by
    funext X Y f
    apply propext
    change HomologicalComplex.quasiIso _ c (E.functor.map f) ↔
      HomologicalComplex.quasiIso _ c f.1 ∧ HomologicalComplex.quasiIso _ c f.2
    simpa only [HomologicalComplex.mem_quasiIso_iff] using productModuleComplexQuasiIso_iff R f
  let Φ : LocalizerMorphism (W.prod W) V :=
    { functor := E.functor
      map := fun X Y f hf => by
        change V.inverseImage E.functor f
        rw [hW]
        exact hf }
  letI : Φ.IsLocalizedEquivalence :=
    LocalizerMorphism.IsLocalizedEquivalence.of_equivalence Φ (by
      change V ≤ (W.prod W).map E.functor
      rw [← hW, MorphismProperty.map_inverseImage_eq_of_isEquivalence])
  let Q : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory (ModuleCat.{v} R) :=
    DerivedCategory.Q
  let P : CochainComplex (ModuleCat.{v} (R × R)) ℤ ⥤
      DerivedCategory (ModuleCat.{v} (R × R)) := DerivedCategory.Q
  letI : (Q.prod Q).IsLocalization (W.prod W) := inferInstance
  letI : P.IsLocalization V := inferInstance
  exact (Φ.localizedFunctor (Q.prod Q) P).asEquivalence

end MO314570

import Mathlib

open CategoryTheory

namespace MO260700

abbrev GradedSpaces := ∀ _ : ℤ, FGModuleCat.{0} ℚ
instance : Preadditive GradedSpaces where
  homGroup V W := show AddCommGroup (∀ j, V j ⟶ W j) from inferInstance
  add_comp _ _ _ f f' g := funext fun j => Preadditive.add_comp _ _ _ (f j) (f' j) (g j)
  comp_add _ _ _ f g g' := funext fun j => Preadditive.comp_add _ _ _ (f j) (g j) (g' j)

abbrev Complexes := CochainComplex (FGModuleCat.{0} ℚ) ℤ

/-- View a graded vector space as a complex with zero differential. -/
noncomputable def zeroDifferential : GradedSpaces ⥤ Complexes where
  obj V :=
    { X := V
      d := fun _ _ => 0
      shape := by simp }
  map f :=
    { f := f
      comm' := by simp }

instance : zeroDifferential.Faithful where
  map_injective {V W} {f g} h := by
    funext j
    exact congrArg (fun m : zeroDifferential.obj V ⟶ zeroDifferential.obj W => m.f j) h

noncomputable instance : zeroDifferential.Full where
  map_surjective f := ⟨f.f, by ext j x; rfl⟩

instance : zeroDifferential.Additive where
  map_add := by intros; ext j x; rfl

abbrev HomotopySpaces := HomotopyCategory (FGModuleCat.{0} ℚ) (ComplexShape.up ℤ)

noncomputable def inclusion : GradedSpaces ⥤ HomotopySpaces :=
  zeroDifferential ⋙ HomotopyCategory.quotient _ _

instance : inclusion.Full := inferInstanceAs (zeroDifferential ⋙
  HomotopyCategory.quotient (FGModuleCat.{0} ℚ) (ComplexShape.up ℤ)).Full

instance : inclusion.Faithful where
  map_injective {V W} {f g} h := by
    funext j
    have H := HomotopyCategory.homotopyOfEq (zeroDifferential.map f)
      (zeroDifferential.map g) h
    have hd : dNext (C := zeroDifferential.obj V) (D := zeroDifferential.obj W) j H.hom = 0 := by
      change (0 : (zeroDifferential.obj V).X j ⟶ (zeroDifferential.obj V).X ((ComplexShape.up ℤ).next j)) ≫ _ = 0
      simp
    have hp : prevD (C := zeroDifferential.obj V) (D := zeroDifferential.obj W) j H.hom = 0 := by
      change _ ≫ (0 : (zeroDifferential.obj W).X ((ComplexShape.up ℤ).prev j) ⟶ (zeroDifferential.obj W).X j) = 0
      simp
    have eq := H.comm j
    rw [hd, hp, zero_add, zero_add] at eq
    exact eq

/-- A linear map has a section on its image, which extends to its codomain. -/
private theorem exists_partialInverse {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (d : V →ₗ[ℚ] W) :
    ∃ s : W →ₗ[ℚ] V, ∀ x, d (s (d x)) = d x := by
  have surj : Function.Surjective d.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  obtain ⟨t, ht⟩ := s.exists_extend
  refine ⟨t, fun x => ?_⟩
  have h₁ := LinearMap.congr_fun ht (d.rangeRestrict x)
  have h₂ := LinearMap.congr_fun hs (d.rangeRestrict x)
  change t (d x) = s (d.rangeRestrict x) at h₁
  rw [h₁]
  exact congrArg Subtype.val h₂

private noncomputable def differential (C : Complexes) (j : ℤ) :
    C.X j →ₗ[ℚ] C.X (j + 1) :=
  (C.d j (j + 1)).hom.hom

private noncomputable def partialInverse (C : Complexes) (j : ℤ) :
    C.X (j + 1) →ₗ[ℚ] C.X j :=
  (exists_partialInverse (differential C j)).choose

private theorem differential_partialInverse (C : Complexes) (j : ℤ) (x : C.X j) :
    differential C j (partialInverse C j (differential C j x)) = differential C j x :=
  (exists_partialInverse (differential C j)).choose_spec x

private theorem differential_squared (C : Complexes) (j : ℤ) (x : C.X j) :
    differential C (j + 1) (differential C j x) = 0 := by
  have h := C.d_comp_d j (j + 1) (j + 1 + 1)
  exact congrArg (fun f : C.X j ⟶ C.X (j + 1 + 1) => f.hom.hom x) h

/-- Remove the incoming boundary and outgoing contractible components. -/
private noncomputable def projection (C : Complexes) (j : ℤ) :
    C.X j →ₗ[ℚ] C.X j :=
  LinearMap.id - (partialInverse C j).comp (differential C j) -
    ((C.d (j - 1) j).hom.hom).comp
      ((exists_partialInverse (C.d (j - 1) j).hom.hom).choose)

private theorem differential_projection (C : Complexes) (j : ℤ) (x : C.X j) :
    differential C j (projection C j x) = 0 := by
  have square := C.d_comp_d (j - 1) j (j + 1)
  have hz := congrArg (fun f : C.X (j - 1) ⟶ C.X (j + 1) =>
    f.hom.hom ((exists_partialInverse (C.d (j - 1) j).hom.hom).choose x)) square
  change differential C j ((C.d (j - 1) j).hom.hom
    ((exists_partialInverse (C.d (j - 1) j).hom.hom).choose x)) = 0 at hz
  simp [projection, differential_partialInverse, hz]

private theorem projection_incoming (C : Complexes) (j : ℤ) (x : C.X (j - 1)) :
    projection C j ((C.d (j - 1) j).hom.hom x) = 0 := by
  have square := C.d_comp_d (j - 1) j (j + 1)
  have hz : differential C j ((C.d (j - 1) j).hom.hom x) = 0 :=
    congrArg (fun f : C.X (j - 1) ⟶ C.X (j + 1) => f.hom.hom x) square
  have hs := (exists_partialInverse (C.d (j - 1) j).hom.hom).choose_spec x
  simp [projection, hz, hs]

private theorem projection_on_cycle_idempotent (C : Complexes) (j : ℤ)
    (x : C.X j) (hx : differential C j x = 0) :
    projection C j (projection C j x) = projection C j x := by
  have he : projection C j x =
      x - (C.d (j - 1) j).hom.hom ((exists_partialInverse (C.d (j - 1) j).hom.hom).choose x) := by
    simp [projection, hx]
  conv_lhs => arg 2; rw [he]
  rw [map_sub, projection_incoming, sub_zero]

/-- Squaring makes the map a projection, since it is already idempotent on cycles. -/
private noncomputable def cycleProjection (C : Complexes) (j : ℤ) :
    C.X j →ₗ[ℚ] C.X j :=
  (projection C j).comp (projection C j)

private theorem cycleProjection_idempotent (C : Complexes) (j : ℤ) (x : C.X j) :
    cycleProjection C j (cycleProjection C j x) = cycleProjection C j x := by
  have h := projection_on_cycle_idempotent C j (projection C j x)
    (differential_projection C j x)
  change projection C j (projection C j (projection C j (projection C j x))) =
    projection C j (projection C j x)
  rw [h, h]

private theorem projection_comp_d (C : Complexes) (i j : ℤ) (x : C.X i) :
    projection C j ((C.d i j).hom.hom x) = 0 := by
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · have hi : i = j - 1 := by change i + 1 = j at h; omega
    subst i
    exact projection_incoming C j x
  · rw [C.shape i j h]
    simp

private theorem d_comp_projection (C : Complexes) (i j : ℤ) (x : C.X i) :
    (C.d i j).hom.hom (projection C i x) = 0 := by
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · change i + 1 = j at h
    subst j
    exact differential_projection C i x
  · rw [C.shape i j h]
    rfl

private noncomputable def projectionMap (C : Complexes) : C ⟶ C where
  f j := FGModuleCat.ofHom (projection C j)
  comm' i j _ := by
    ext x
    change (C.d i j).hom.hom (projection C i x) = projection C j ((C.d i j).hom.hom x)
    rw [d_comp_projection, projection_comp_d]

private noncomputable def splittingHomotopy (C : Complexes) :
    Homotopy (𝟙 C) (projectionMap C) where
  hom i j := if (ComplexShape.up ℤ).Rel j i then
    FGModuleCat.ofHom ((exists_partialInverse (C.d j i).hom.hom).choose) else 0
  zero i j hij := if_neg hij
  comm j := by
    have hn : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
    have hp : (ComplexShape.up ℤ).Rel (j - 1) j := by
      change j - 1 + 1 = j
      omega
    rw [dNext_eq _ hn, prevD_eq _ hp, if_pos hn, if_pos hp]
    ext x
    change x = partialInverse C j (differential C j x) +
      (C.d (j - 1) j).hom.hom ((exists_partialInverse (C.d (j - 1) j).hom.hom).choose x) +
      projection C j x
    simp only [projection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel

private noncomputable def projectedSpaces (C : Complexes) : GradedSpaces :=
  fun j => FGModuleCat.of ℚ (LinearMap.range (cycleProjection C j))

private noncomputable def toProjected (C : Complexes) :
    C ⟶ zeroDifferential.obj (projectedSpaces C) where
  f j := FGModuleCat.ofHom (cycleProjection C j).rangeRestrict
  comm' i j _ := by
    ext x
    apply Subtype.ext
    change 0 = projection C j (projection C j ((C.d i j).hom.hom x))
    rw [projection_comp_d, map_zero]

private noncomputable def fromProjected (C : Complexes) :
    zeroDifferential.obj (projectedSpaces C) ⟶ C where
  f j := FGModuleCat.ofHom (LinearMap.range (cycleProjection C j)).subtype
  comm' i j _ := by
    ext x
    obtain ⟨y, hy⟩ := x.property
    change (C.d i j).hom.hom x.val = 0
    rw [← hy]
    exact d_comp_projection C i j (projection C i y)

/-- Every cochain complex of rational vector spaces splits in the homotopy category. -/
noncomputable def splitting (C : Complexes) :
    HomotopyEquiv C (zeroDifferential.obj (projectedSpaces C)) where
  hom := toProjected C
  inv := fromProjected C
  homotopyHomInvId := by
    have h : toProjected C ≫ fromProjected C = projectionMap C ≫ projectionMap C := by
      ext j x
      rfl
    rw [h]
    exact ((splittingHomotopy C).symm.compLeftId (projectionMap C)).trans
      (splittingHomotopy C).symm
  homotopyInvHomId := by
    have h : fromProjected C ≫ toProjected C = 𝟙 _ := by
      ext j x
      apply Subtype.ext
      obtain ⟨y, hy⟩ := x.property
      change cycleProjection C j x.val = x.val
      rw [← hy, cycleProjection_idempotent]
    rw [h]

instance : inclusion.EssSurj where
  mem_essImage Y :=
    ⟨projectedSpaces Y.as, ⟨(HomotopyCategory.isoOfHomotopyEquiv (splitting Y.as)).symm⟩⟩

instance : Limits.HasFiniteProducts GradedSpaces :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence
    (piEquivalenceFunctorDiscrete ℤ (FGModuleCat.{0} ℚ)).functor⟩

noncomputable instance : Abelian GradedSpaces :=
  abelianOfEquivalence (piEquivalenceFunctorDiscrete ℤ (FGModuleCat.{0} ℚ)).functor

instance : inclusion.Additive := inferInstanceAs (zeroDifferential ⋙
  HomotopyCategory.quotient (FGModuleCat.{0} ℚ) (ComplexShape.up ℤ)).Additive

private theorem component_epi {V W : GradedSpaces} (f : V ⟶ W) [Epi f] (j : ℤ) :
    Epi (f j) := by
  let F := (piEquivalenceFunctorDiscrete ℤ (FGModuleCat.{0} ℚ)).functor ⋙
    (evaluation (Discrete ℤ) (FGModuleCat.{0} ℚ)).obj ⟨j⟩
  change Epi (F.map f)
  infer_instance

private theorem vector_section {V W : FGModuleCat.{0} ℚ} (f : V ⟶ W) [Epi f] :
    ∃ s : W ⟶ V, s ≫ f = 𝟙 W := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have hf : Function.Surjective f.hom.hom := (ModuleCat.epi_iff_surjective (F.map f)).mp inferInstance
  let : Module.Free ℚ W := Module.Free.of_divisionRing ℚ W
  let : Module.Projective ℚ W := Module.Projective.of_free
  obtain ⟨s, hs⟩ := f.hom.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨FGModuleCat.ofHom s, FGModuleCat.hom_ext hs⟩

noncomputable def gradedSection {V W : GradedSpaces} (f : V ⟶ W) [Epi f] :
    W ⟶ V := fun j =>
  letI := component_epi f j
  (vector_section (f j)).choose

theorem gradedSection_comp {V W : GradedSpaces} (f : V ⟶ W) [Epi f] :
    gradedSection f ≫ f = 𝟙 W := by
  funext j
  let := component_epi f j
  exact (vector_section (f j)).choose_spec

noncomputable def splitExact {S : ShortComplex GradedSpaces} (h : S.ShortExact) :
    S.Splitting :=
  letI := h.epi_g
  ShortComplex.Splitting.ofExactOfSection S h.exact (gradedSection S.g)
    (gradedSection_comp S.g) h.mono_f

open Limits Pretriangulated in
theorem splitting_distinguished {T : Type*} [Category T] [HasZeroObject T]
    [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] {S : ShortComplex T} (s : S.Splitting) :
    Triangle.mk S.f S.g 0 ∈ distinguishedTriangles (C := T) := by
  let Tr := binaryBiproductTriangle S.X₁ S.X₃
  have e : Triangle.mk S.f S.g 0 ≅ Tr :=
    Triangle.isoMk _ _ (Iso.refl _) s.isoBinaryBiproduct (Iso.refl _)
      (by
        change S.f ≫ biprod.lift s.r S.g = 𝟙 S.X₁ ≫ biprod.inl
        rw [Category.id_comp]
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, biprod.inl_fst]
          exact s.f_r
        · rw [Category.assoc, biprod.lift_snd, biprod.inl_snd]
          exact S.zero)
      (by
        change S.g ≫ 𝟙 S.X₃ = biprod.lift s.r S.g ≫ biprod.snd
        rw [Category.comp_id, biprod.lift_snd])
      (by
        dsimp [Tr, binaryBiproductTriangle, Triangle.mk]
        simp)
  exact isomorphic_distinguished _ (binaryBiproductTriangle_distinguished _ _) _ e

open Pretriangulated in
theorem splitExact_distinguished (S : ShortComplex GradedSpaces) (h : S.ShortExact) :
    Triangle.mk (inclusion.map S.f) (inclusion.map S.g) 0 ∈
      distinguishedTriangles (C := HomotopySpaces) :=
  splitting_distinguished ((splitExact h).map inclusion)

abbrev SmallVectorSpaces := SmallModel.{0} (FGModuleCat.{0} ℚ)

noncomputable def gradedSmallEquivalence :
    GradedSpaces ≌ (ℤ → SmallVectorSpaces) :=
  (piEquivalenceFunctorDiscrete ℤ (FGModuleCat.{0} ℚ)).trans
    (((equivSmallModel (FGModuleCat.{0} ℚ)).congrRight (E := Discrete ℤ)).trans
      (piEquivalenceFunctorDiscrete ℤ SmallVectorSpaces).symm)

instance : inclusion.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩

theorem homotopySpaces_essentiallySmall : EssentiallySmall.{0} HomotopySpaces :=
  EssentiallySmall.mk' (inclusion.asEquivalence.symm.trans gradedSmallEquivalence)

end MO260700

import Mathlib

open CategoryTheory

namespace MO260700

abbrev GradedSpaces := ∀ _ : ℤ, ModuleCat ℚ
instance : Preadditive GradedSpaces where
  homGroup V W := show AddCommGroup (∀ j, V j ⟶ W j) from inferInstance
  add_comp _ _ _ f f' g := funext fun j => Preadditive.add_comp _ _ _ (f j) (f' j) (g j)
  comp_add _ _ _ f g g' := funext fun j => Preadditive.comp_add _ _ _ (f j) (g j) (g' j)

abbrev Complexes := CochainComplex (ModuleCat ℚ) ℤ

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

abbrev HomotopySpaces := HomotopyCategory (ModuleCat ℚ) (ComplexShape.up ℤ)

noncomputable def inclusion : GradedSpaces ⥤ HomotopySpaces :=
  zeroDifferential ⋙ HomotopyCategory.quotient _ _

instance : inclusion.Full := inferInstanceAs (zeroDifferential ⋙
  HomotopyCategory.quotient (ModuleCat ℚ) (ComplexShape.up ℤ)).Full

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
  (C.d j (j + 1)).hom

private noncomputable def partialInverse (C : Complexes) (j : ℤ) :
    C.X (j + 1) →ₗ[ℚ] C.X j :=
  (exists_partialInverse (differential C j)).choose

private theorem differential_partialInverse (C : Complexes) (j : ℤ) (x : C.X j) :
    differential C j (partialInverse C j (differential C j x)) = differential C j x :=
  (exists_partialInverse (differential C j)).choose_spec x

private theorem differential_squared (C : Complexes) (j : ℤ) (x : C.X j) :
    differential C (j + 1) (differential C j x) = 0 := by
  have h := C.d_comp_d j (j + 1) (j + 1 + 1)
  exact congrArg (fun f : C.X j ⟶ C.X (j + 1 + 1) => f.hom x) h

/-- Remove the incoming boundary and outgoing contractible components. -/
private noncomputable def projection (C : Complexes) (j : ℤ) :
    C.X j →ₗ[ℚ] C.X j :=
  LinearMap.id - (partialInverse C j).comp (differential C j) -
    ((C.d (j - 1) j).hom).comp
      ((exists_partialInverse (C.d (j - 1) j).hom).choose)

private theorem differential_projection (C : Complexes) (j : ℤ) (x : C.X j) :
    differential C j (projection C j x) = 0 := by
  have square := C.d_comp_d (j - 1) j (j + 1)
  have hz := congrArg (fun f : C.X (j - 1) ⟶ C.X (j + 1) =>
    f.hom ((exists_partialInverse (C.d (j - 1) j).hom).choose x)) square
  change differential C j ((C.d (j - 1) j).hom
    ((exists_partialInverse (C.d (j - 1) j).hom).choose x)) = 0 at hz
  simp [projection, differential_partialInverse, hz]

private theorem projection_incoming (C : Complexes) (j : ℤ) (x : C.X (j - 1)) :
    projection C j ((C.d (j - 1) j).hom x) = 0 := by
  have square := C.d_comp_d (j - 1) j (j + 1)
  have hz : differential C j ((C.d (j - 1) j).hom x) = 0 :=
    congrArg (fun f : C.X (j - 1) ⟶ C.X (j + 1) => f.hom x) square
  have hs := (exists_partialInverse (C.d (j - 1) j).hom).choose_spec x
  simp [projection, hz, hs]

end MO260700

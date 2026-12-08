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

end MO260700

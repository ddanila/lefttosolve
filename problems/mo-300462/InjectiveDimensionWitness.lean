import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Dimension

namespace MO300462

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cocycle outside the previous coboundary range gives an injective-dimension bound. -/
theorem injectiveDimension_ge_of_cocycle {X Y : C} (P : ProjectiveResolution X)
    (n : ℕ) (f : P.complex.X (n + 1) ⟶ Y)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hn : ∀ g : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ g ≠ f) :
    (n + 1 : ℕ) ≤ injectiveDimension Y := by
  let := HasExt.standard C
  apply (injectiveDimension_ge_iff Y (n + 1)).mpr
  intro h
  let : HasInjectiveDimensionLT Y (n + 1) := h
  have hz := Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT
    (P.extMk f (n + 2) rfl hf) (n + 1) le_rfl
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mp hz
  exact hn g hg

end MO300462

import OMAStatements.S_gorenstein_symmetry_conjecture

/-!
Comparison with Haruhisa Enomoto's Theorem A and the Palomar entry
PALOMAR-2026-12-23-000024 v1. The input of refutes is the proposition from
Challenge.lean at 367386c9e37a50334d516d6854c715747e1794d4, in universe 0.
The algebra and its homological dimensions come from the external result.
-/

open CategoryTheory
open scoped MulOpposite

namespace RegularModuleCheck

def HasCounterexample (k : Type) [Field k] : Prop :=
  ∃ (A : Type) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A),
    (∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of A A) n) ∧
    (∀ n : ℕ, ¬ HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n)

def AllFieldsRefutation : Prop :=
  ∀ (k : Type) [Field k], HasCounterexample k

/-- On the source, op(a) acts by right multiplication by a.
On the target it acts by left multiplication in the opposite ring. -/
def rightRegular (A : Type) [Ring A] : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ :=
  { MulOpposite.opAddEquiv with
    map_smul' := fun _ _ => rfl }

theorem rightDimension (A : Type) [Ring A] :
    injectiveDimension (ModuleCat.of Aᵐᵒᵖ A) =
      injectiveDimension (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) :=
  injectiveDimension_eq_of_iso (rightRegular A).toModuleIso

theorem overField (k : Type) [Field k] (h : HasCounterexample k) :
    ¬ (type_of% @OMA.S_gorenstein_symmetry_conjecture.main) := by
  obtain ⟨A, r, a, fin, hL, hR⟩ := h
  intro symmetry
  have hleft : injectiveDimension (ModuleCat.of A A) < ⊤ :=
    lt_top_iff_ne_top.mpr ((injectiveDimension_ne_top_iff _).mpr hL)
  have hright := (symmetry k A fin).mp hleft
  rw [rightDimension] at hright
  obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff _).mp hright.ne
  exact hR n hn

theorem refutes (h : AllFieldsRefutation) :
    ¬ (type_of% @OMA.S_gorenstein_symmetry_conjecture.main) :=
  overField ℚ (h ℚ)

#print axioms rightDimension
#print axioms overField
#print axioms refutes

end RegularModuleCheck

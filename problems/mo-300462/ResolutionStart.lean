/-
The construction is adapted from Mathlib.CategoryTheory.Abelian.Projective.Resolution
(Copyright (c) 2022 Jujian Zhang, Apache-2.0).
-/
import Mathlib.CategoryTheory.Abelian.Ext

namespace MO300462

open CategoryTheory CategoryTheory.Limits CategoryTheory.Projective

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
variable {P₁ P₀ X : C} (d : P₁ ⟶ P₀)

set_option backward.isDefEq.respectTransparency false in
private def extendComplex : ChainComplex C ℕ :=
  ChainComplex.mk' P₀ P₁ d (fun f => ⟨_, Projective.d f, by simp⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem extendComplex_exactAt_succ (n : ℕ) :
    (extendComplex d).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', extendComplex,
    ChainComplex.mk', ChainComplex.mk, ChainComplex.of_d]
  match n with
  | 0 => apply exact_d_f
  | n + 1 => apply exact_d_f

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Extend two prescribed projective terms and an exact augmentation to a resolution. -/
def extendResolution [Projective P₀] [Projective P₁]
    (e : P₀ ⟶ X) [Epi e] (w : d ≫ e = 0)
    (h : (ShortComplex.mk d e w).Exact) : ProjectiveResolution X where
  complex := extendComplex d
  projective n := by
    obtain (_ | _ | _ | n) := n
    · exact ‹Projective P₀›
    · exact ‹Projective P₁›
    · apply Projective.projective_over
    · apply Projective.projective_over
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨e, by simpa [extendComplex] using w⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨h, ‹Epi e›⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [extendComplex]) (by simp)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply extendComplex_exactAt_succ
      · apply ChainComplex.exactAt_succ_single_obj⟩

theorem extendResolution_X_one [Projective P₀] [Projective P₁]
    (e : P₀ ⟶ X) [Epi e] (w : d ≫ e = 0)
    (h : (ShortComplex.mk d e w).Exact) :
    (extendResolution d e w h).complex.X 1 = P₁ := rfl

end

end MO300462

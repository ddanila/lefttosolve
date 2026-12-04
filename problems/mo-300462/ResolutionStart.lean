import ResolutionOfExactAugmentation

namespace MO300462

open CategoryTheory CategoryTheory.Limits CategoryTheory.Projective

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
variable {P₁ P₀ X : C} (d : P₁ ⟶ P₀)

private def extendStep : ℕ → Arrow C
  | 0 => Arrow.mk d
  | n + 1 => Arrow.mk (Projective.d (extendStep n).hom)

private abbrev extendObject (n : ℕ) : C := (extendStep d n).right

private abbrev extendDifferential (n : ℕ) : extendObject d (n + 1) ⟶ extendObject d n :=
  (extendStep d n).hom

private theorem extendSquare (n : ℕ) :
    extendDifferential d (n + 1) ≫ extendDifferential d n = 0 := by
  let f := (extendStep d n).hom
  change (Projective.π (kernel f) ≫ kernel.ι f) ≫ f = 0
  rw [Category.assoc, kernel.condition, comp_zero]

/-- Extend two prescribed projective terms and an exact augmentation to a resolution. -/
def extendResolution [Projective P₀] [Projective P₁]
    (e : P₀ ⟶ X) [Epi e] (w : d ≫ e = 0)
    (h : (ShortComplex.mk d e w).Exact) : ProjectiveResolution X := by
  refine @resolutionOfExactAugmentation C _ _ X (extendObject d) (fun n => ?_)
    (extendDifferential d) (extendSquare d) (fun n => ?_) e ‹Epi e› w h
  · rcases n with _ | _ | n
    · exact ‹Projective P₀›
    · exact ‹Projective P₁›
    · exact Projective.projective_over _
  · exact exact_d_f (extendStep d n).hom

theorem extendResolution_X_one [Projective P₀] [Projective P₁]
    (e : P₀ ⟶ X) [Epi e] (w : d ≫ e = 0)
    (h : (ShortComplex.mk d e w).Exact) :
    (extendResolution d e w h).complex.X 1 = P₁ := rfl

end

end MO300462

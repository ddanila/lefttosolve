import Algebra

namespace MO300462

abbrev ResolutionIndex := Fin 5

def rightResolutionVertex : ResolutionIndex → Vertex := ![0, 1, 3, 4, 6]
def leftResolutionVertex : ResolutionIndex → Vertex := ![6, 5, 3, 2, 0]

/-- Positions in the Hom complex whose diagonal bimodule corner is nonzero. -/
def nonzeroCorners (degree : ℕ) : Finset (ResolutionIndex × ResolutionIndex) :=
  Finset.univ.filter fun p =>
    p.1.val + p.2.val = degree ∧ Allowed (leftResolutionVertex p.2) (rightResolutionVertex p.1)

theorem nonzeroCorners_four : nonzeroCorners 4 = {(0, 4), (2, 2), (4, 0)} := by decide
theorem nonzeroCorners_five : nonzeroCorners 5 = {(1, 4), (2, 3), (3, 2), (4, 1)} := by decide
theorem nonzeroCorners_six : nonzeroCorners 6 = ∅ := by decide

variable (K : Type*) [Field K]

/-- The signed degree-four coboundary in the chosen bases. -/
def degreeFourCoboundary : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun x := ![x 0, x 1, x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

theorem degreeFive_class_outside_range :
    ![(0 : K), 1, 0, 0] ∉ (degreeFourCoboundary K).range := by
  rintro ⟨x, hx⟩
  have h₁ := congrFun hx (1 : Fin 4)
  have h₂ := congrFun hx (2 : Fin 4)
  change x 1 = 1 at h₁
  change x 1 = 0 at h₂
  exact one_ne_zero (h₁.symm.trans h₂)

end MO300462

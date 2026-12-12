import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.RingTheory.TwoSidedIdeal.Basic

open Filter ZeroAtInfty

namespace MO365240

variable {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A]

/-- Multiplication of a section by a compactly supported real weight. -/
noncomputable def weightedSection (w : C(X, ℝ)) (hw : HasCompactSupport w) (g : C₀(X, A)) :
    C₀(X, A) :=
  ⟨⟨fun x => w x • g x, w.continuous.smul g.continuous⟩,
    (hw.mono fun _ h hz => h (by simp [hz])).is_zero_at_infty⟩

@[simp]
theorem weightedSection_apply (w : C(X, ℝ)) (hw : HasCompactSupport w)
    (g : C₀(X, A)) (x : X) :
    weightedSection w hw g x = w x • g x := rfl

/-- A compactly supported real weight preserves membership in a closed ideal,
including when the coefficient algebra is nonunital. -/
theorem weightedSection_mem (I : TwoSidedIdeal C₀(X, A))
    (hI : IsClosed (I : Set C₀(X, A))) (w : C(X, ℝ)) (hw : HasCompactSupport w)
    {g : C₀(X, A)} (hg : g ∈ I) : weightedSection w hw g ∈ I := by
  let := CStarAlgebra.spectralOrder (C₀(X, A))
  let := CStarAlgebra.spectralOrderedRing (C₀(X, A))
  let v := weightedSection w hw g
  have ht := (CStarAlgebra.increasingApproximateUnit (A := C₀(X, A))).tendsto_mul_right v
  apply hI.mem_of_tendsto ht
  apply Eventually.of_forall
  intro u
  have he : u * v = weightedSection w hw u * g := by
    ext x
    simp [v, ZeroAtInftyContinuousMap.mul_apply, mul_smul_comm, smul_mul_assoc]
  rw [he]
  exact I.mul_mem_left _ _ hg

end MO365240

import BimoduleTotalDifferential
import BimoduleAugmentation

namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

def zeroBidegree : Bidegree 0 := ⟨(0, 0), rfl⟩

theorem eq_zeroBidegree (p : Bidegree 0) : p = zeroBidegree := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have := p.property
    change p.val.1.val = 0
    omega
  · apply Fin.ext
    have := p.property
    change p.val.2.val = 0
    omega

noncomputable def totalAugmentation : resolutionTerm K 0 →ₗ[Enveloping K] simpleBimodule K :=
  (simpleBimoduleAugmentation K).comp
    (DirectSum.component (Enveloping K) (Bidegree 0) (resolutionCorner K 0) zeroBidegree)

theorem totalAugmentation_apply_lof
    (x : BimoduleProjective K 6 0) :
    totalAugmentation K (DirectSum.lof (Enveloping K) _ _ zeroBidegree x) =
      simpleBimoduleAugmentation K x := by
  let v : resolutionTerm K 0 := DirectSum.lof (Enveloping K) _ (resolutionCorner K 0) zeroBidegree x
  change simpleBimoduleAugmentation K (v zeroBidegree) = simpleBimoduleAugmentation K x
  exact congrArg (simpleBimoduleAugmentation K)
    (DirectSum.lof_apply (M := resolutionCorner K 0) (Enveloping K) zeroBidegree x)

theorem totalAugmentation_surjective : Function.Surjective (totalAugmentation K) := by
  intro y
  obtain ⟨x, hx⟩ := simpleBimoduleAugmentation_surjective K y
  refine ⟨DirectSum.lof (Enveloping K) _ _ zeroBidegree x, ?_⟩
  exact (totalAugmentation_apply_lof K x).trans hx

end MO300462

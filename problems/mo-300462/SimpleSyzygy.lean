import SimpleSupport
import IntervalDimension

namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem simple_evaluation_syzygy
    (X : ModuleCat.{u} (OppositeAlgebra K)) [Simple X]
    [Module K X] [IsScalarTower K (OppositeAlgebra K) X]
    (i : Vertex) (hi : ∀ x : X, vertexEnd K i x = x ∧ arrowEnd K x = 0)
    (v : X) (hv : v ≠ 0) :
    Function.Surjective (vertexEvaluation K i v) ∧
    ((LinearMap.ker (vertexEvaluation K i v) = ⊥) ∨
      ∃ (j : Vertex) (_ : j.val = i.val + 1)
        (f : VertexProjective K j →ₗ[OppositeAlgebra K]
          LinearMap.ker (vertexEvaluation K i v)), Function.Surjective f) := by
  let e := vertexEvaluation K i v
  have he : v ∈ e.range := by
    simpa using vertexEvaluation_contains_arrow K i v (hi v).1 0
  have her : e.range = ⊤ := (eq_bot_or_eq_top e.range).resolve_left (fun h => by
    rw [h, Submodule.mem_bot] at he
    exact hv he)
  refine ⟨LinearMap.range_eq_top.mp her, ?_⟩
  have htop : (arrowEnd K ^ 0 : Module.End K X) v ≠ 0 := by simpa using hv
  have hnil : (arrowEnd K : Module.End K X) ^ (0 + 1) = 0 := by
    rw [Nat.zero_add, pow_one]
    exact LinearMap.ext fun x => (hi x).2
  by_cases h : 0 + 1 < lengths i
  · let j : PathIndex i := ⟨tailStart i 0 h, tailStart_allowed i 0 h⟩
    obtain ⟨f, hf⟩ := tail_projective_surjection K i v (hi v).1 0 htop hnil j rfl
    exact Or.inr ⟨j.val, rfl, f, hf⟩
  · exact Or.inl (vertexEvaluation_kernel_eq_bot K i v (hi v).1 0 htop hnil
      (Nat.le_of_not_gt h))

end MO300462

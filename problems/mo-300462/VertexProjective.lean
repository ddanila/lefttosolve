import GradedProjection

namespace MO300462

open CategoryTheory

variable (K : Type*) [Field K]

abbrev OppositeAlgebra := (CounterexampleAlgebra K)ᵐᵒᵖ

abbrev regularVertexProjection (i : Vertex) : Module.End (OppositeAlgebra K) (OppositeAlgebra K) :=
  LinearMap.mulRight (OppositeAlgebra K) (MulOpposite.op (vertexUnit K i))

abbrev VertexProjective (i : Vertex) :=
  LinearMap.range (regularVertexProjection K i)

theorem regularVertexProjection_sq (i : Vertex) :
    regularVertexProjection K i * regularVertexProjection K i = regularVertexProjection K i := by
  apply LinearMap.ext
  intro a
  change (a * MulOpposite.op (vertexUnit K i)) * MulOpposite.op (vertexUnit K i) =
    a * MulOpposite.op (vertexUnit K i)
  rw [mul_assoc, ← MulOpposite.op_mul, vertexUnit_mul_self]

theorem mem_vertexProjective_iff (i : Vertex) (a : OppositeAlgebra K) :
    a ∈ VertexProjective K i ↔ a * MulOpposite.op (vertexUnit K i) = a :=
  LinearMap.IsIdempotentElem.mem_range_iff (regularVertexProjection_sq K i)

instance vertexProjective_isProjective (i : Vertex) :
    Module.Projective (OppositeAlgebra K) (VertexProjective K i) := by
  let includeMap : VertexProjective K i →ₗ[OppositeAlgebra K] OppositeAlgebra K :=
    (VertexProjective K i).subtype
  let retractMap : OppositeAlgebra K →ₗ[OppositeAlgebra K] VertexProjective K i :=
    (regularVertexProjection K i).rangeRestrict
  refine Module.Projective.of_split (R := OppositeAlgebra K)
    (M := OppositeAlgebra K) (P := ↥(VertexProjective K i)) includeMap retractMap ?_
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (mem_vertexProjective_iff K i a.val).mp a.property

theorem vertexProjective_projective (i : Vertex) :
    Projective (ModuleCat.of (OppositeAlgebra K) (VertexProjective K i)) := by
  infer_instance

section Evaluation

variable {M : Type*} [AddCommGroup M] [Module (OppositeAlgebra K) M]

def vertexEvaluation (i : Vertex) (v : M) : VertexProjective K i →ₗ[OppositeAlgebra K] M where
  toFun a := a.val • v
  map_add' a b := add_smul a.val b.val v
  map_smul' a b := mul_smul a b.val v

theorem vertexEvaluation_contains_arrow (i : Vertex) (v : M)
    (hv : MulOpposite.op (vertexUnit K i) • v = v) (n : ℕ) :
    MulOpposite.op (arrowSum K ^ n) • v ∈ LinearMap.range (vertexEvaluation K i v) := by
  refine ⟨⟨regularVertexProjection K i (MulOpposite.op (arrowSum K ^ n)), ⟨_, rfl⟩⟩, ?_⟩
  change (MulOpposite.op (arrowSum K ^ n) * MulOpposite.op (vertexUnit K i)) • v =
    MulOpposite.op (arrowSum K ^ n) • v
  rw [mul_smul, hv]

variable [Module K M] [IsScalarTower K (OppositeAlgebra K) M]

theorem vertexEvaluation_surjective (i : Vertex) (v : M) (last : ℕ)
    (hv : vertexEnd K i v = v)
    (hspan : Submodule.span K {x | ∃ j ≤ last, (arrowEnd K ^ j : Module.End K M) v = x} = ⊤) :
    Function.Surjective (vertexEvaluation K i v) := by
  have hsub :
      Submodule.span K {x | ∃ j ≤ last, (arrowEnd K ^ j : Module.End K M) v = x} ≤
        (LinearMap.range (vertexEvaluation K i v)).restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    rw [arrowEnd_pow]
    exact vertexEvaluation_contains_arrow K i v hv j
  intro x
  exact hsub (hspan ▸ Submodule.mem_top)

end Evaluation

end MO300462

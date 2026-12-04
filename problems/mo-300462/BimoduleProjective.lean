import PathCoordinates
import OMAStatements.S_mo_300462

namespace MO300462

open CategoryTheory TensorProduct
open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]
set_option synthInstance.maxHeartbeats 150000

abbrev Enveloping := CounterexampleAlgebra K ⊗[K] OppositeAlgebra K

abbrev diagonalVertex (i j : Vertex) : Enveloping K :=
  vertexUnit K i ⊗ₜ[K] MulOpposite.op (vertexUnit K j)

theorem diagonalVertex_mul_self (i j : Vertex) :
    diagonalVertex K i j * diagonalVertex K i j = diagonalVertex K i j := by
  rw [diagonalVertex, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    vertexUnit_mul_self, vertexUnit_mul_self]

abbrev bimoduleProjection (i j : Vertex) : Module.End (Enveloping K) (Enveloping K) :=
  LinearMap.mulRight (Enveloping K) (diagonalVertex K i j)

abbrev BimoduleProjective (i j : Vertex) := LinearMap.range (bimoduleProjection K i j)

theorem bimoduleProjection_sq (i j : Vertex) :
    bimoduleProjection K i j * bimoduleProjection K i j = bimoduleProjection K i j := by
  apply LinearMap.ext
  intro a
  change (a * diagonalVertex K i j) * diagonalVertex K i j = a * diagonalVertex K i j
  rw [mul_assoc, diagonalVertex_mul_self]

theorem mem_bimoduleProjective_iff (i j : Vertex) (a : Enveloping K) :
    a ∈ BimoduleProjective K i j ↔ a * diagonalVertex K i j = a :=
  LinearMap.IsIdempotentElem.mem_range_iff (bimoduleProjection_sq K i j)

instance bimoduleProjective_isProjective (i j : Vertex) :
    Module.Projective (Enveloping K) (BimoduleProjective K i j) := by
  let includeMap := (BimoduleProjective K i j).subtype
  let retractMap := (bimoduleProjection K i j).rangeRestrict
  refine Module.Projective.of_split includeMap retractMap ?_
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (mem_bimoduleProjective_iff K i j a.val).mp a.property

def bimoduleGenerator (i j : Vertex) : BimoduleProjective K i j :=
  ⟨diagonalVertex K i j, (mem_bimoduleProjective_iff K i j _).mpr
    (diagonalVertex_mul_self K i j)⟩

section Evaluation

variable {M : Type u} [AddCommGroup M] [Module (Enveloping K) M]

def bimoduleEvaluation (i j : Vertex) (v : M) :
    BimoduleProjective K i j →ₗ[Enveloping K] M where
  toFun a := a.val • v
  map_add' a b := add_smul a.val b.val v
  map_smul' a b := mul_smul a b.val v

theorem bimoduleEvaluation_generator (i j : Vertex) (v : M)
    (hv : diagonalVertex K i j • v = v) :
    bimoduleEvaluation K i j v (bimoduleGenerator K i j) = v := hv

set_option maxHeartbeats 800000 in
theorem bimoduleHom_generator (i j : Vertex)
    (f : BimoduleProjective K i j →ₗ[Enveloping K] M) :
    diagonalVertex K i j • f (bimoduleGenerator K i j) = f (bimoduleGenerator K i j) := by
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  exact diagonalVertex_mul_self K i j

set_option maxHeartbeats 800000 in
theorem bimoduleEvaluation_recovers (i j : Vertex)
    (f : BimoduleProjective K i j →ₗ[Enveloping K] M) :
    bimoduleEvaluation K i j (f (bimoduleGenerator K i j)) = f := by
  apply LinearMap.ext
  intro a
  change a.val • f (bimoduleGenerator K i j) = f a
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  exact (mem_bimoduleProjective_iff K i j a.val).mp a.property

end Evaluation

theorem regular_diagonal_action (i j : Vertex)
    (x : regularBimodule K (CounterexampleAlgebra K)) :
    diagonalVertex K i j • x = vertexUnit K i * (show CounterexampleAlgebra K from x) * vertexUnit K j := by
  let a : CounterexampleAlgebra K := x
  change vertexUnit K i * (a * vertexUnit K j) = vertexUnit K i * a * vertexUnit K j
  rw [mul_assoc]

end MO300462

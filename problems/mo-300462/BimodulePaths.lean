import BimoduleCorners

namespace MO300462

open TensorProduct OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

/-- A pair of paths in the projective indexed by the left endpoint i and right start j. -/
def bimodulePath (i j s t : Vertex) (hs : s ≤ i) (ht : j ≤ t) :
    BimoduleProjective K i j :=
  ⟨imageUnit K s i hs ⊗ₜ[K] MulOpposite.op (imageUnit K j t ht), by
    apply (mem_bimoduleProjective_iff K i j _).mpr
    change (_ ⊗ₜ[K] _) * (_ ⊗ₜ[K] _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      imageUnit_mul K s i i hs le_rfl, imageUnit_mul K j j t le_rfl ht]⟩

theorem bimodulePath_source (i j s t : Vertex) (hs : s ≤ i) (ht : j ≤ t) :
    (diagonalVertex K s t • bimodulePath K i j s t hs ht : BimoduleProjective K i j) =
      bimodulePath K i j s t hs ht := by
  apply Subtype.ext
  change (diagonalVertex K s t) *
    (imageUnit K s i hs ⊗ₜ[K] MulOpposite.op (imageUnit K j t ht)) = _
  rw [diagonalVertex, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    imageUnit_mul K s s i le_rfl hs, imageUnit_mul K j t t ht le_rfl]
  rfl

/-- Precomposition by the map given by a path pair concatenates these paths with the image. -/
theorem bimoduleEvaluation_path (i j s t : Vertex) (hs : s ≤ i) (ht : j ≤ t)
    (x : regularBimodule K (CounterexampleAlgebra K)) :
    (bimoduleEvaluation K i j x (bimodulePath K i j s t hs ht) : CounterexampleAlgebra K) =
      imageUnit K s i hs * (show CounterexampleAlgebra K from x) * imageUnit K j t ht := by
  let a : CounterexampleAlgebra K := x
  change imageUnit K s i hs * (a * imageUnit K j t ht) = _
  rw [mul_assoc]

theorem bimodulePath_evaluation_imageUnit (i j s t : Vertex)
    (hs : s ≤ i) (hij : i ≤ j) (ht : j ≤ t) :
    (bimoduleEvaluation K i j (M := regularBimodule K (CounterexampleAlgebra K))
      (imageUnit K i j hij) (bimodulePath K i j s t hs ht) : CounterexampleAlgebra K) =
      imageUnit K s t (hs.trans (hij.trans ht)) := by
  change imageUnit K s i hs * (imageUnit K i j hij * imageUnit K j t ht) = _
  rw [← mul_assoc, imageUnit_mul K s i j hs hij,
    imageUnit_mul K s j t (hs.trans hij) ht]

end MO300462

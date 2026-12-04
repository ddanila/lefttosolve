import BimodulePathBasis

namespace MO300462

open TensorProduct

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000 in
theorem bimoduleEvaluation_pathPair (i j s t a b : Vertex)
    (hs : s ≤ i) (ht : j ≤ t) (ha : a ≤ s) (hb : t ≤ b) :
    bimoduleEvaluation K s t (bimodulePath K i j s t hs ht)
      (bimodulePath K s t a b ha hb) =
      bimodulePath K i j a b (ha.trans hs) (ht.trans hb) := by
  apply Subtype.ext
  change (imageUnit K a s ha ⊗ₜ[K] MulOpposite.op (imageUnit K t b hb)) *
      (imageUnit K s i hs ⊗ₜ[K] MulOpposite.op (imageUnit K j t ht)) =
    imageUnit K a i (ha.trans hs) ⊗ₜ[K] MulOpposite.op (imageUnit K j b (ht.trans hb))
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    imageUnit_mul K a s i ha hs, imageUnit_mul K j t b ht hb]

set_option maxHeartbeats 800000 in
theorem bimodulePath_eq_zero_of_forbidden (i j a b : Vertex) (ha : a ≤ i) (hb : j ≤ b)
    (h : ¬ Allowed a i ∨ ¬ Allowed j b) :
    bimodulePath K i j a b ha hb = 0 := by
  apply Subtype.ext
  change imageUnit K a i ha ⊗ₜ[K] MulOpposite.op (imageUnit K j b hb) = 0
  rcases h with h | h
  · rw [(imageUnit_eq_zero_iff K a i ha).mpr h, zero_tmul]
  · rw [(imageUnit_eq_zero_iff K j b hb).mpr h, MulOpposite.op_zero, tmul_zero]

end MO300462

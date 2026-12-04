import BimodulePaths
import VertexCharacter

namespace MO300462

open CategoryTheory TensorProduct

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

def simpleBimoduleCharacter : Enveloping K →ₐ[K] K :=
  Algebra.TensorProduct.lift (vertexCharacter K 6) (oppositeVertexCharacter K 0)
    (fun a b => show Commute (vertexCharacter K 6 a) (oppositeVertexCharacter K 0 b) from mul_comm _ _)

def simpleBimodule : ModuleCat.{u} (Enveloping K) :=
  letI : Module (Enveloping K) K := Module.compHom K (simpleBimoduleCharacter K).toRingHom
  ModuleCat.of _ K

private theorem vertexCharacter_path (i j q : Vertex) (h : i ≤ j) :
    vertexCharacter K q (imageUnit K i j h) =
      if i = q ∧ j = q then 1 else 0 := rfl

noncomputable def simpleBimoduleAugmentation :
    BimoduleProjective K 6 0 →ₗ[Enveloping K] simpleBimodule K :=
  bimoduleEvaluation K 6 0 (show simpleBimodule K from (1 : K))

set_option backward.isDefEq.respectTransparency false in
theorem simpleBimoduleAugmentation_path (a b : Vertex) (ha : a ≤ 6) (hb : 0 ≤ b) :
    (show K from simpleBimoduleAugmentation K (bimodulePath K 6 0 a b ha hb)) =
      if a = 6 ∧ b = 0 then 1 else 0 := by
  change simpleBimoduleCharacter K
    (imageUnit K a 6 ha ⊗ₜ[K] MulOpposite.op (imageUnit K 0 b hb)) * 1 = _
  rw [mul_one, simpleBimoduleCharacter, Algebra.TensorProduct.lift_tmul]
  change vertexCharacter K 6 (imageUnit K a 6 ha) *
    vertexCharacter K 0 (imageUnit K 0 b hb) = _
  rw [vertexCharacter_path, vertexCharacter_path]
  by_cases h : a = 6 <;> by_cases h' : b = 0 <;> simp [h, h']

theorem simpleBimoduleAugmentation_surjective :
    Function.Surjective (simpleBimoduleAugmentation K) := by
  intro x
  let c : K := x
  let g := bimodulePath K 6 0 6 0 le_rfl le_rfl
  have hg : (show K from simpleBimoduleAugmentation K g) = (1 : K) := by
    exact (simpleBimoduleAugmentation_path K 6 0 le_rfl le_rfl).trans (if_pos ⟨rfl, rfl⟩)
  apply Exists.intro ((algebraMap K (Enveloping K) c) • g)
  rw [map_smul]
  change simpleBimoduleCharacter K (algebraMap K (Enveloping K) c) *
    (show K from simpleBimoduleAugmentation K g) = c
  rw [(simpleBimoduleCharacter K).commutes, hg, mul_one]
  rfl

end MO300462

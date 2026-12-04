import TailProjective
import PathShift

namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

theorem submodule_arrow_pow_coe {V : Type*} [AddCommGroup V] [Module K V]
    [Module (OppositeAlgebra K) V] [IsScalarTower K (OppositeAlgebra K) V]
    (S : Submodule (OppositeAlgebra K) V) (n : ℕ) (x : S) :
    ((arrowEnd K (M := ↥S) ^ n : Module.End K S) x : V) = (arrowEnd K ^ n : Module.End K V) x := by
  rw [arrowEnd_pow, arrowEnd_pow]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem tail_is_chain (i : Vertex) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0)
    (j₀ : PathIndex i) (hj₀ : j₀.val.val = i.val + last + 1) :
    let S : Submodule (OppositeAlgebra K) (VertexProjective K i) := (vertexEvaluation K i v).ker
    let tailLast := lengths i - (last + 2)
    ∃ w : S, vertexEnd K j₀.val w = w ∧
      (arrowEnd K (M := ↥S) ^ tailLast : Module.End K S) w ≠ 0 ∧
      (arrowEnd K (M := ↥S) : Module.End K S) ^ (tailLast + 1) = 0 ∧
      Submodule.span K {x : S | ∃ n ≤ tailLast, (arrowEnd K (M := ↥S) ^ n : Module.End K S) w = x} = ⊤ := by
  dsimp only
  let S : Submodule (OppositeAlgebra K) (VertexProjective K i) := (vertexEvaluation K i v).ker
  let tailLast := lengths i - (last + 2)
  change ∃ w : S, vertexEnd K j₀.val w = w ∧
      (arrowEnd K (M := ↥S) ^ tailLast : Module.End K S) w ≠ 0 ∧
      (arrowEnd K (M := ↥S) : Module.End K S) ^ (tailLast + 1) = 0 ∧
      Submodule.span K {x : S | ∃ n ≤ tailLast, (arrowEnd K (M := ↥S) ^ n : Module.End K S) w = x} = ⊤
  have hjbound := j₀.property.2
  have hend : i.val + lengths i ≤ 7 := (show ∀ x : Vertex, x.val + lengths x ≤ 7 by decide) i
  have he0 : projectivePath K i j₀ ∈ S := LinearMap.mem_ker.mpr
    ((vertexEvaluation_path_eq_zero_iff K i j₀ v hv last htop hnil).mpr (by omega))
  let w : S := ⟨projectivePath K i j₀, he0⟩
  have hS := vertexEvaluation_kernel_span K i v hv last htop hnil
  let jend : PathIndex i :=
    ⟨⟨j₀.val.val + tailLast, by dsimp [tailLast]; omega⟩,
      ⟨by change i.val ≤ j₀.val.val + tailLast; omega, by dsimp [tailLast]; omega⟩⟩
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change MulOpposite.op (vertexUnit K j₀.val) *
      MulOpposite.op (imageUnit K i j₀.val j₀.property.1) =
        MulOpposite.op (imageUnit K i j₀.val j₀.property.1)
    rw [← MulOpposite.op_mul, imageUnit_mul]
  · intro h
    have hh := congrArg (fun x : S => x.val) h
    change ((arrowEnd K (M := ↥S) ^ tailLast : Module.End K S) w : VertexProjective K i) = 0 at hh
    rw [submodule_arrow_pow_coe] at hh
    change (arrowEnd K ^ tailLast : Module.End K (VertexProjective K i))
      (projectivePath K i j₀) = 0 at hh
    rw [projectivePath_arrow_pow K i j₀ jend tailLast rfl] at hh
    exact (projectivePath_independent K i).ne_zero jend hh
  · let T : Module.End K (VertexProjective K i) := arrowEnd K ^ (tailLast + 1)
    have hker : S.restrictScalars K ≤ T.ker := by
      change ((vertexEvaluation K i v).ker.restrictScalars K) ≤ _
      rw [hS]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact LinearMap.mem_ker.mpr (projectivePath_arrow_pow_eq_zero K i j (tailLast+1)
        (by dsimp [tailLast]; omega))
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((arrowEnd K (M := ↥S) ^ (tailLast + 1) : Module.End K S) x : VertexProjective K i) = 0
    rw [submodule_arrow_pow_coe]
    exact LinearMap.mem_ker.mp (hker x.property)
  · let W := Submodule.span K {x : S | ∃ n ≤ tailLast, (arrowEnd K (M := ↥S) ^ n : Module.End K S) w = x}
    let inc : S →ₗ[K] VertexProjective K i := S.subtype.restrictScalars K
    have hW : S.restrictScalars K ≤ W.map inc := by
      change ((vertexEvaluation K i v).ker.restrictScalars K) ≤ _
      rw [hS]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      let n := j.val.val - j₀.val.val
      have hj' := j.property.2
      have hn : n ≤ tailLast := by dsimp [n, tailLast]; omega
      have hjn : j.val.val = j₀.val.val + n := by dsimp [n]; omega
      refine ⟨(arrowEnd K (M := ↥S) ^ n : Module.End K S) w, Submodule.subset_span ⟨n, hn, rfl⟩, ?_⟩
      change ((arrowEnd K (M := ↥S) ^ n : Module.End K S) w : VertexProjective K i) = projectivePath K i j
      rw [submodule_arrow_pow_coe]
      exact projectivePath_arrow_pow K i j₀ j n hjn
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (hW x.property)
    have hyx : y = x := Subtype.ext (show y.val = x.val from he)
    exact hyx ▸ hy

end

end MO300462

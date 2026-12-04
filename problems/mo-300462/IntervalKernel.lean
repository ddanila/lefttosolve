import PathCoordinates

namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

theorem vertexEvaluation_kernel_coordinates (i : Vertex) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0)
    (a : VertexProjective K i) :
    vertexEvaluation K i v a = 0 ↔
      ∀ j : PathIndex i, j.val.val - i.val ≤ last → (projectivePathBasis K i).repr a j = 0 := by
  classical
  let _ : Fintype (PathIndex i) := inferInstanceAs (Fintype {j : Vertex // Allowed i j})
  let b := projectivePathBasis K i
  let F : VertexProjective K i →ₗ[K] M := (vertexEvaluation K i v).restrictScalars K
  change F a = 0 ↔ ∀ j : PathIndex i, j.val.val - i.val ≤ last → b.repr a j = 0
  have he : F a = ∑ j : PathIndex i,
      b.repr a j • (arrowEnd K ^ (j.val.val - i.val) : Module.End K M) v := by
    conv_lhs => rw [← b.sum_repr a]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change vertexEvaluation K i v (b j) = _
    rw [show b j = projectivePath K i j from Module.Basis.mk_apply _ _ _,
      vertexEvaluation_path K i j v hv]
  rw [he]
  constructor
  · intro hs j hj
    have hh := congrArg (vertexEnd K j.val) hs
    simp only [map_sum, map_smul, map_zero] at hh
    rw [Finset.sum_eq_single j] at hh
    · have hle : i.val ≤ j.val.val := j.property.1
      rw [vertex_after_end K v i j.val (j.val.val - i.val) hv (by omega)] at hh
      refine (smul_eq_zero.mp hh).resolve_right ?_
      intro hz
      apply htop
      let n := j.val.val - i.val
      have hn : last = (last - n) + n := by omega
      rw [hn, pow_add, Module.End.mul_apply, hz, map_zero]
    · intro l _ hlj
      have hle : i.val ≤ l.val.val := l.property.1
      rw [vertex_after_end_of_ne K v i j.val (l.val.val - i.val) hv, smul_zero]
      intro h
      apply hlj
      exact Subtype.ext (Fin.ext (by omega))
    · simp
  · intro hc
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val.val - i.val ≤ last
    · rw [hc j hj, zero_smul]
    · rw [pow_eq_zero_of_le (by omega : last + 1 ≤ j.val.val - i.val) hnil,
        LinearMap.zero_apply, smul_zero]

theorem vertexEvaluation_kernel_span (i : Vertex) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0) :
    (LinearMap.ker (vertexEvaluation K i v)).restrictScalars K =
      Submodule.span K {a | ∃ j : PathIndex i,
        last < j.val.val - i.val ∧ projectivePath K i j = a} := by
  classical
  let _ : Fintype (PathIndex i) := inferInstanceAs (Fintype {j : Vertex // Allowed i j})
  apply le_antisymm
  · intro a ha
    have ha' : vertexEvaluation K i v a = 0 := LinearMap.mem_ker.mp ha
    have hc := (vertexEvaluation_kernel_coordinates K i v hv last htop hnil a).mp ha'
    let b := projectivePathBasis K i
    rw [← b.sum_repr a]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val.val - i.val ≤ last
    · rw [show b.repr a j = 0 from hc j hj, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨j, by omega, (Module.Basis.mk_apply _ _ _).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr
      ((vertexEvaluation_path_eq_zero_iff K i j v hv last htop hnil).mpr hj)

end

end MO300462

import VertexProjective

namespace MO300462

variable (K : Type*) [Field K]

def triangularCoordinate (i j : Vertex) : Tri K →ₗ[K] K where
  toFun a := a.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem vanishing_coordinate (i j : Vertex) (h : Allowed i j) :
    ((vanishing K).asIdeal.restrictScalars K) ≤ LinearMap.ker (triangularCoordinate K i j) := by
  intro a ha
  have hm : a ∈ vanishing K := TwoSidedIdeal.mem_asIdeal.mp ha
  have hz : ∀ i j, Allowed i j → a.val i j = 0 := by
    simpa only [vanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using hm
  exact LinearMap.mem_ker.mpr (hz i j h)

def pathCoordinate (i j : Vertex) (h : Allowed i j) : CounterexampleAlgebra K →ₗ[K] K :=
  ((vanishing K).asIdeal.restrictScalars K).liftQ
    (triangularCoordinate K i j) (vanishing_coordinate K i j h)

theorem pathCoordinate_imageUnit (i j a b : Vertex) (h : Allowed i j) (hab : a ≤ b) :
    pathCoordinate K i j h (imageUnit K a b hab) =
      if a = i ∧ b = j then 1 else 0 := rfl

abbrev PathIndex (i : Vertex) := {j : Vertex // Allowed i j}

def projectivePath (i : Vertex) (j : PathIndex i) : VertexProjective K i :=
  ⟨MulOpposite.op (imageUnit K i j.val j.property.1), by
    apply (mem_vertexProjective_iff K i _).mpr
    rw [← MulOpposite.op_mul, imageUnit_mul]⟩

theorem projectivePath_independent (i : Vertex) :
    LinearIndependent K (projectivePath K i) := by
  classical
  let _ : Fintype (PathIndex i) := inferInstanceAs (Fintype {j : Vertex // Allowed i j})
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let coordinate : VertexProjective K i →ₗ[K] K :=
    (pathCoordinate K i j.val j.property).comp
      (MulOpposite.opLinearEquiv K).symm.toLinearMap |>.comp
        ((VertexProjective K i).subtype.restrictScalars K)
  have he := congrArg coordinate hc
  simp only [map_sum, map_smul, map_zero] at he
  rw [Finset.sum_eq_single j] at he
  · have hself : coordinate (projectivePath K i j) = 1 := by
      change pathCoordinate K i j.val j.property (imageUnit K i j.val j.property.1) = 1
      rw [pathCoordinate_imageUnit]
      simp
    simpa [hself] using he
  · intro l _ hlj
    have hne : l.val ≠ j.val := fun h => hlj (Subtype.ext h)
    have hzero : coordinate (projectivePath K i l) = 0 := by
      change pathCoordinate K i j.val j.property (imageUnit K i l.val l.property.1) = 0
      rw [pathCoordinate_imageUnit]
      simp [hne]
    rw [hzero, smul_zero]
  · simp

theorem projectivePath_spans (i : Vertex) :
    Submodule.span K (Set.range (projectivePath K i)) = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  let F : OppositeAlgebra K →ₗ[K] VertexProjective K i :=
    (regularVertexProjection K i).rangeRestrict.restrictScalars K
  have ha : F (MulOpposite.op a.val.unop) = a := by
    apply Subtype.ext
    exact (mem_vertexProjective_iff K i a.val).mp a.property
  obtain ⟨c, hc⟩ := path_expansion K a.val.unop
  rw [← ha, hc]
  simp only [Finset.op_sum, MulOpposite.op_smul, map_sum, map_smul]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  by_cases hk : k = i
  · subst k
    by_cases h : Allowed i j
    · have hF : F (MulOpposite.op (pathOrZero K i j)) = projectivePath K i ⟨j, h⟩ := by
        apply Subtype.ext
        change MulOpposite.op (pathOrZero K i j) * MulOpposite.op (vertexUnit K i) =
          MulOpposite.op (imageUnit K i j h.1)
        rw [← MulOpposite.op_mul, pathOrZero, dif_pos h, imageUnit_mul]
      rw [hF]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simp [pathOrZero, h]
  · have hF : F (MulOpposite.op (pathOrZero K k j)) = 0 := by
      apply Subtype.ext
      change MulOpposite.op (pathOrZero K k j) * MulOpposite.op (vertexUnit K i) = 0
      by_cases h : Allowed k j
      · rw [← MulOpposite.op_mul, pathOrZero, dif_pos h,
          imageUnit_mul_of_ne K i i k j le_rfl h.1 (fun e => hk e.symm), MulOpposite.op_zero]
      · simp [pathOrZero, h]
    rw [hF]
    exact Submodule.zero_mem _

noncomputable def projectivePathBasis (i : Vertex) :
    Module.Basis (PathIndex i) K (VertexProjective K i) :=
  Module.Basis.mk (projectivePath_independent K i) (ge_of_eq (projectivePath_spans K i))

section Evaluation

variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

theorem vertexEvaluation_path (i : Vertex) (j : PathIndex i) (v : M)
    (hv : vertexEnd K i v = v) :
    vertexEvaluation K i v (projectivePath K i j) =
      (arrowEnd K ^ (j.val.val - i.val) : Module.End K M) v := by
  let n := j.val.val - i.val
  have hn : j.val.val = i.val + n := by
    have hle : i.val ≤ j.val.val := j.property.1
    dsimp [n]
    omega
  change MulOpposite.op (imageUnit K i j.val j.property.1) • v =
    (arrowEnd K ^ n : Module.End K M) v
  rw [← vertex_arrow_path K i j.val n hn, ← vertex_after_arrow K v i j.val n hv,
    ← arrowEnd_pow]
  exact vertex_after_end K v i j.val n hv hn

theorem vertexEvaluation_path_eq_zero_iff (i : Vertex) (j : PathIndex i) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0) :
    vertexEvaluation K i v (projectivePath K i j) = 0 ↔
      last < j.val.val - i.val := by
  rw [vertexEvaluation_path K i j v hv]
  let n := j.val.val - i.val
  let T : Module.End K M := arrowEnd K
  change (T ^ n) v = 0 ↔ last < n
  constructor
  · intro h
    by_contra! hle
    apply htop
    change (T ^ last) v = 0
    rw [show last = (last-n)+n by omega, pow_add, Module.End.mul_apply, h, map_zero]
  · intro h
    rw [pow_eq_zero_of_le (Nat.succ_le_of_lt h) hnil, LinearMap.zero_apply]

end Evaluation

end MO300462

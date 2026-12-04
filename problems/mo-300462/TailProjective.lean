import IntervalKernel

namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

theorem vertexEvaluation_kernel_eq_bot (i : Vertex) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0)
    (hfull : lengths i ≤ last + 1) :
    LinearMap.ker (vertexEvaluation K i v) = ⊥ := by
  have he := vertexEvaluation_kernel_span K i v hv last htop hnil
  have hempty : {a | ∃ j : PathIndex i, last < j.val.val - i.val ∧ projectivePath K i j = a} =
      (∅ : Set (VertexProjective K i)) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨j, hj, _⟩
    have hu := j.property.2
    omega
  rw [hempty, Submodule.span_empty] at he
  apply eq_bot_iff.mpr
  intro a ha
  have ha' : a ∈ (LinearMap.ker (vertexEvaluation K i v)).restrictScalars K := ha
  rw [he] at ha'
  simpa only [Submodule.mem_bot] using ha'

theorem tail_projective_range (i : Vertex) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0)
    (j₀ : PathIndex i) (hj₀ : j₀.val.val = i.val + last + 1) :
    LinearMap.range (vertexEvaluation K j₀.val (projectivePath K i j₀)) =
      LinearMap.ker (vertexEvaluation K i v) := by
  let e := vertexEvaluation K i v
  let F := vertexEvaluation K j₀.val (projectivePath K i j₀)
  have he0 : e (projectivePath K i j₀) = 0 :=
    (vertexEvaluation_path_eq_zero_iff K i j₀ v hv last htop hnil).mpr (by omega)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change ((a.val : OppositeAlgebra K) * (projectivePath K i j₀).val) • v = 0
    rw [mul_smul]
    change a.val • e (projectivePath K i j₀) = 0
    rw [he0, smul_zero]
  · have hs : (LinearMap.ker e).restrictScalars K ≤ (LinearMap.range F).restrictScalars K := by
      change (LinearMap.ker (vertexEvaluation K i v)).restrictScalars K ≤ _
      rw [vertexEvaluation_kernel_span K i v hv last htop hnil]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hle : j₀.val ≤ j.val := by change j₀.val.val ≤ j.val.val; omega
      have htail : Allowed j₀.val j.val :=
        (allowed_subpaths j.property j₀.property.1 hle).2
      refine ⟨projectivePath K j₀.val ⟨j.val, htail⟩, ?_⟩
      apply Subtype.ext
      change MulOpposite.op (imageUnit K j₀.val j.val hle) *
        MulOpposite.op (imageUnit K i j₀.val j₀.property.1) =
          MulOpposite.op (imageUnit K i j.val j.property.1)
      rw [← MulOpposite.op_mul, imageUnit_mul]
    exact hs

theorem tail_projective_surjection (i : Vertex) (v : M)
    (hv : vertexEnd K i v = v) (last : ℕ)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0)
    (j₀ : PathIndex i) (hj₀ : j₀.val.val = i.val + last + 1) :
    ∃ f : VertexProjective K j₀.val →ₗ[OppositeAlgebra K]
        LinearMap.ker (vertexEvaluation K i v), Function.Surjective f := by
  let F := vertexEvaluation K j₀.val (projectivePath K i j₀)
  have hr : F.range = (vertexEvaluation K i v).ker :=
    tail_projective_range K i v hv last htop hnil j₀ hj₀
  refine ⟨F.codRestrict _ (fun x => hr ▸ LinearMap.mem_range_self F x), ?_⟩
  intro y
  have hy : y.val ∈ F.range := hr.symm ▸ y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

end

end MO300462

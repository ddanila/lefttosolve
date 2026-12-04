import AlgebraPathBasis
import BimodulePaths

namespace MO300462

open TensorProduct

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

noncomputable def envelopingPathBasis :
    Module.Basis (SurvivingPath × SurvivingPath) K (Enveloping K) :=
  (algebraPathBasis K).tensorProduct ((algebraPathBasis K).map (MulOpposite.opLinearEquiv K))

theorem envelopingPathBasis_apply (p q : SurvivingPath) :
    envelopingPathBasis K (p, q) = pathBasisVector K p ⊗ₜ[K] MulOpposite.op (pathBasisVector K q) := by
  rw [envelopingPathBasis, Module.Basis.tensorProduct_apply, Module.Basis.map_apply,
    algebraPathBasis_apply, algebraPathBasis_apply]
  rfl

abbrev BimodulePathIndex (i j : Vertex) :=
  {p : Vertex × Vertex // Allowed p.1 i ∧ Allowed j p.2}

def bimodulePathVector (i j : Vertex) (p : BimodulePathIndex i j) :
    BimoduleProjective K i j :=
  bimodulePath K i j p.val.1 p.val.2 p.property.1.1 p.property.2.1

def pathPairIndex (i j : Vertex) (p : BimodulePathIndex i j) :
    SurvivingPath × SurvivingPath :=
  (⟨(p.val.1, i), p.property.1⟩, ⟨(j, p.val.2), p.property.2⟩)

theorem pathPairIndex_injective (i j : Vertex) : Function.Injective (pathPairIndex i j) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext
    (congrArg (fun z : SurvivingPath × SurvivingPath => z.1.val.1) h)
    (congrArg (fun z : SurvivingPath × SurvivingPath => z.2.val.2) h)

private theorem bimodulePathVector_independent (i j : Vertex) :
    LinearIndependent K (bimodulePathVector K i j) := by
  apply LinearIndependent.of_comp (f := (BimoduleProjective K i j).subtype.restrictScalars K)
  have he := (envelopingPathBasis K).linearIndependent.comp (pathPairIndex i j)
    (pathPairIndex_injective i j)
  convert he using 1
  funext p
  exact (envelopingPathBasis_apply K (pathPairIndex i j p).1 (pathPairIndex i j p).2).symm

set_option maxHeartbeats 1000000 in
private theorem bimodulePathVector_spans (i j : Vertex) :
    Submodule.span K (Set.range (bimodulePathVector K i j)) = ⊤ := by
  classical
  let F : Enveloping K →ₗ[K] BimoduleProjective K i j :=
    (bimoduleProjection K i j).rangeRestrict.restrictScalars K
  let b := envelopingPathBasis K
  apply eq_top_iff.mpr
  intro x _
  have hx : F x.val = x := by
    apply Subtype.ext
    exact (mem_bimoduleProjective_iff K i j x.val).mp x.property
  have hsum : F x.val = ∑ z : SurvivingPath × SurvivingPath, b.repr x.val z • F (b z) := by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  rw [← hx, hsum]
  apply Submodule.sum_mem
  rintro ⟨p, q⟩ _
  apply Submodule.smul_mem
  have he : (F (b (p, q))).val =
      (pathBasisVector K p ⊗ₜ[K] MulOpposite.op (pathBasisVector K q)) * diagonalVertex K i j := by
    change b (p, q) * diagonalVertex K i j = _
    rw [envelopingPathBasis_apply]
  by_cases hp : p.val.2 = i
  · by_cases hq : q.val.1 = j
    · let z : BimodulePathIndex i j := ⟨(p.val.1, q.val.2), hp ▸ p.property, hq ▸ q.property⟩
      have hz : F (b (p, q)) = bimodulePathVector K i j z := by
        apply Subtype.ext
        rw [he]
        rcases p with ⟨⟨a, k⟩, hk⟩
        rcases q with ⟨⟨l, d⟩, hl⟩
        change k = i at hp
        change l = j at hq
        subst k
        subst l
        change (imageUnit K a i hk.1 ⊗ₜ[K] MulOpposite.op (imageUnit K j d hl.1)) *
          diagonalVertex K i j = imageUnit K a i hk.1 ⊗ₜ[K] MulOpposite.op (imageUnit K j d hl.1)
        rw [diagonalVertex, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          imageUnit_mul K a i i hk.1 le_rfl, imageUnit_mul K j j d le_rfl hl.1]
      rw [hz]
      exact Submodule.subset_span ⟨z, rfl⟩
    · suffices hz : F (b (p, q)) = 0 by rw [hz]; exact Submodule.zero_mem _
      apply Subtype.ext
      rw [he]
      change (imageUnit K p.val.1 p.val.2 p.property.1 ⊗ₜ[K]
        MulOpposite.op (imageUnit K q.val.1 q.val.2 q.property.1)) *
        diagonalVertex K i j = 0
      rw [diagonalVertex, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        imageUnit_mul_of_ne K j j q.val.1 q.val.2 le_rfl q.property.1 (Ne.symm hq),
        MulOpposite.op_zero, tmul_zero]
  · suffices hz : F (b (p, q)) = 0 by rw [hz]; exact Submodule.zero_mem _
    apply Subtype.ext
    rw [he]
    change (imageUnit K p.val.1 p.val.2 p.property.1 ⊗ₜ[K]
      MulOpposite.op (imageUnit K q.val.1 q.val.2 q.property.1)) *
      diagonalVertex K i j = 0
    rw [diagonalVertex, Algebra.TensorProduct.tmul_mul_tmul,
      imageUnit_mul_of_ne K p.val.1 p.val.2 i i p.property.1 le_rfl hp, zero_tmul]

noncomputable def bimodulePathBasis (i j : Vertex) :
    Module.Basis (BimodulePathIndex i j) K (BimoduleProjective K i j) :=
  Module.Basis.mk (bimodulePathVector_independent K i j) (ge_of_eq (bimodulePathVector_spans K i j))

theorem bimodulePathBasis_apply (i j : Vertex) (p : BimodulePathIndex i j) :
    bimodulePathBasis K i j p = bimodulePathVector K i j p :=
  Module.Basis.mk_apply _ _ _

end MO300462

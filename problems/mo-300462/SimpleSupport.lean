import ReflectedInterval
import PathCoordinates

namespace MO300462

open CategoryTheory
open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem simple_right_vertex_support (X : ModuleCat.{u} (OppositeAlgebra K)) [Simple X]
    [Module K X] [IsScalarTower K (OppositeAlgebra K) X] :
    ∃ i : Vertex, ∀ x : X, vertexEnd K i x = x ∧ arrowEnd K x = 0 := by
  have hX : IsIndecomposable X := by
    refine ⟨Simple.not_isZero X, ?_⟩
    rintro Y Z ⟨e⟩
    exact (indecomposable_of_simple X).2 Y Z e
  obtain ⟨last, start, finish, b, hf, hall, hg, ha⟩ :=
    indecomposable_interval_basis K X hX
  let w := b (Fin.last last)
  have hw : w ≠ 0 := b.ne_zero _
  have hgrade : vertexEnd K finish w = w := by
    change vertexEnd K finish (b (Fin.last last)) = _
    rw [hg, if_pos (show finish.val = start.val + (Fin.last last).val from hf)]
  have hkill : arrowEnd K w = 0 := by
    change arrowEnd K (b (Fin.last last)) = _
    rw [ha, dif_neg (by simp)]
  let F := vertexEvaluation K finish w
  have he : w ∈ F.range := by
    have h := vertexEvaluation_contains_arrow K finish w hgrade 0
    simpa using h
  have hF : F.range = ⊤ := (eq_bot_or_eq_top F.range).resolve_left (fun h => by
    rw [h, Submodule.mem_bot] at he
    exact hw he)
  have line : F.range.restrictScalars K ≤ K ∙ w := by
    rintro _ ⟨a, rfl⟩
    classical
    let _ : Fintype (PathIndex finish) :=
      inferInstanceAs (Fintype {j : Vertex // Allowed finish j})
    let basis := projectivePathBasis K finish
    let G : VertexProjective K finish →ₗ[K] X := F.restrictScalars K
    change G a ∈ K ∙ w
    have hsum : G a = ∑ j : PathIndex finish, G (basis.repr a j • basis j) := by
      rw [← map_sum, basis.sum_repr]
    rw [hsum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    change vertexEvaluation K finish w (basis j) ∈ K ∙ w
    rw [show basis j = projectivePath K finish j from Module.Basis.mk_apply _ _ _,
      vertexEvaluation_path K finish j w hgrade]
    cases h : j.val.val - finish.val with
    | zero => simpa only [pow_zero, Module.End.one_apply] using Submodule.mem_span_singleton_self w (R := K)
    | succ n =>
      rw [pow_succ, Module.End.mul_apply, hkill, map_zero]
      exact Submodule.zero_mem _
  refine ⟨finish, ?_⟩
  intro x
  have hx : x ∈ F.range := hF ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (line hx)
  rw [map_smul, hgrade, map_smul, hkill, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Reflection transfers the vertex support statement to left simple modules. -/
theorem simple_left_vertex_support (X : ModuleCat.{u} (CounterexampleAlgebra K)) [Simple X] :
    ∃ i : Vertex, ∀ x : X, vertexUnit K i • x = x ∧ arrowSum K • x = 0 := by
  let e := (reflectionEquiv K).symm.toRingEquiv
  let F := ModuleCat.restrictScalars e.toRingHom
  let : F.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  let Y := F.obj X
  let : Simple Y := simple_obj F X
  let : Module K Y := Module.compHom Y (algebraMap K (OppositeAlgebra K))
  let : IsScalarTower K (OppositeAlgebra K) Y :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨i, hi⟩ := simple_right_vertex_support K Y
  refine ⟨i.rev, fun x => ?_⟩
  have hv : e (MulOpposite.op (vertexUnit K i)) = vertexUnit K i.rev := by
    apply (reflectionEquiv K).injective
    change (reflectionEquiv K) ((reflectionEquiv K).symm _) = reflectionHom K (vertexUnit K i.rev)
    rw [AlgEquiv.apply_symm_apply, reflection_vertex, Fin.rev_rev]
  have ha : e (MulOpposite.op (arrowSum K)) = arrowSum K := by
    apply (reflectionEquiv K).injective
    change (reflectionEquiv K) ((reflectionEquiv K).symm _) = reflectionHom K (arrowSum K)
    rw [AlgEquiv.apply_symm_apply, reflection_arrow]
  have h := hi (show Y from x)
  change e (MulOpposite.op (vertexUnit K i)) • x = x ∧
    e (MulOpposite.op (arrowSum K)) • x = 0 at h
  simpa only [hv, ha] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A map from a vertex projective to a module supported at another vertex vanishes. -/
theorem vertexProjective_hom_eq_zero {X : Type u} [AddCommGroup X]
    [Module (OppositeAlgebra K) X] {i j : Vertex} (hij : i ≠ j)
    (hj : ∀ x : X, MulOpposite.op (vertexUnit K j) • x = x)
    (f : VertexProjective K i →ₗ[OppositeAlgebra K] X) : f = 0 := by
  let e : VertexProjective K i :=
    ⟨MulOpposite.op (vertexUnit K i), (mem_vertexProjective_iff K i _).mpr
      (by rw [← MulOpposite.op_mul, vertexUnit_mul_self])⟩
  have he : (MulOpposite.op (vertexUnit K i) • e : VertexProjective K i) = e := by
    apply Subtype.ext
    change MulOpposite.op (vertexUnit K i) * MulOpposite.op (vertexUnit K i) =
      MulOpposite.op (vertexUnit K i)
    rw [← MulOpposite.op_mul, vertexUnit_mul_self]
  have hzero : f e = 0 := by
    calc
      f e = MulOpposite.op (vertexUnit K i) • f e := by rw [← map_smul, he]
      _ = 0 := by
        conv_lhs => rw [← hj (f e)]
        rw [← mul_smul, ← MulOpposite.op_mul, vertexUnit_mul_of_ne K hij.symm,
          MulOpposite.op_zero, zero_smul]
  ext a
  have ha : (a.val • e : VertexProjective K i) = a := by
    apply Subtype.ext
    exact (mem_vertexProjective_iff K i a.val).mp a.property
  change f a = 0
  calc
    f a = f (a.val • e) := congrArg f ha.symm
    _ = a.val • f e := f.map_smul _ _
    _ = 0 := by rw [hzero, smul_zero]

end MO300462

import GradedProjection
import OMAStatements.S_mo_300462

namespace MO300462

open CategoryTheory Limits
open OMA.S_mo_300462

variable (K : Type*) [Field K]

theorem indecomposable_projection_range
    (X : ModuleCat (CounterexampleAlgebra K)ᵐᵒᵖ) (hX : IsIndecomposable X)
    (P : Module.End (CounterexampleAlgebra K)ᵐᵒᵖ X)
    (hP : P * P = P) (hNZ : P ≠ 0) : LinearMap.range P = ⊤ := by
  let R := (CounterexampleAlgebra K)ᵐᵒᵖ
  let Y := ModuleCat.of R (LinearMap.range P)
  let Z := ModuleCat.of R (LinearMap.ker P)
  have hc : IsCompl (LinearMap.range P) (LinearMap.ker P) :=
    LinearMap.IsIdempotentElem.isCompl hP
  let e : (Y ⊞ Z) ≅ X := (ModuleCat.biprodIsoProd Y Z) ≪≫
    (Submodule.prodEquivOfIsCompl _ _ hc).toModuleIso
  have hnY : ¬ IsZero Y := by
    intro hy
    let _ : Subsingleton Y := ModuleCat.isZero_iff_subsingleton.mp hy
    apply hNZ
    ext x
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨P x, ⟨x, rfl⟩⟩ : Y) (0 : Y))
  have hz : IsZero Z := (hX.2 Y Z ⟨e.symm⟩).resolve_left hnY
  let _ : Subsingleton Z := ModuleCat.isZero_iff_subsingleton.mp hz
  have hker : LinearMap.ker P = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have eq := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Z) (0 : Z))
    change x = (0 : X) at eq
    simpa only [Submodule.mem_bot] using eq
  have hsup := hc.sup_eq_top
  rwa [hker, sup_bot_eq] at hsup

theorem indecomposable_chain_span
    (X : ModuleCat (CounterexampleAlgebra K)ᵐᵒᵖ) (hX : IsIndecomposable X)
    [Module K X] [IsScalarTower K (CounterexampleAlgebra K)ᵐᵒᵖ X] :
    ∃ (last : ℕ) (start finish : Vertex) (v : X),
      finish.val = start.val + last ∧ Allowed start finish ∧
      vertexEnd K start v = v ∧ (arrowEnd K ^ last : Module.End K X) v ≠ 0 ∧
      (arrowEnd K : Module.End K X) ^ (last + 1) = 0 ∧
      Submodule.span K {x | ∃ i ≤ last, (arrowEnd K ^ i : Module.End K X) v = x} = ⊤ := by
  let _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp
    (fun hs => hX.1 (ModuleCat.isZero_iff_subsingleton.mpr hs))
  obtain ⟨last, start, v, hv, htop, hnil⟩ := exists_longest_homogeneous_chain K (M := X)
  obtain ⟨finish, hf⟩ : ∃ j : Vertex, j.val = start.val + last := by
    by_contra! h
    apply htop
    rw [← sum_vertex_smul K ((arrowEnd K ^ last : Module.End K X) v)]
    apply Finset.sum_eq_zero
    intro j _
    exact vertex_after_end_of_ne K v start j last hv (h j)
  have allowed : Allowed start finish := by
    by_contra hn
    apply htop
    rw [← vertex_after_end K v start finish last hv hf, arrowEnd_pow]
    change MulOpposite.op (vertexUnit K finish) • (MulOpposite.op (arrowSum K ^ last) • v) = 0
    rw [vertex_after_arrow K v start finish last hv,
      vertex_arrow_path K start finish last hf, (imageUnit_eq_zero_iff K _ _ _).mpr hn,
      MulOpposite.op_zero, zero_smul]
  obtain ⟨P, hP, hrange⟩ := exists_module_chain_projection K v start last hv htop hnil
  let w := (arrowEnd K ^ last : Module.End K X) v
  have hw : w ∈ LinearMap.range P :=
    (hrange w).2 (Submodule.subset_span ⟨last, le_rfl, rfl⟩)
  have hp0 : P ≠ 0 := by
    intro h
    rw [h, LinearMap.range_zero, Submodule.mem_bot] at hw
    exact htop hw
  have hR := indecomposable_projection_range K X hX P hP hp0
  refine ⟨last, start, finish, v, hf, allowed, hv, htop, hnil, ?_⟩
  apply eq_top_iff.mpr
  intro x _
  exact (hrange x).mp (hR ▸ Submodule.mem_top)

theorem homogeneous_chain_independent
    {X : Type*} [AddCommGroup X] [Module K X]
    [Module (CounterexampleAlgebra K)ᵐᵒᵖ X]
    [IsScalarTower K (CounterexampleAlgebra K)ᵐᵒᵖ X]
    (v : X) (start finish : Vertex) (last : ℕ)
    (hf : finish.val = start.val + last) (hv : vertexEnd K start v = v)
    (htop : (arrowEnd K ^ last : Module.End K X) v ≠ 0) :
    LinearIndependent K (fun i : Fin (last+1) => (arrowEnd K ^ i.val : Module.End K X) v) := by
  let T : Module.End K X := arrowEnd K
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hi : i.val ≤ last := Nat.le_of_lt_succ i.isLt
  have hz : (T ^ i.val) v ≠ 0 := by
    intro h
    apply htop
    change (T ^ last) v = 0
    rw [show last = (last - i.val) + i.val by omega, pow_add, Module.End.mul_apply, h, map_zero]
  let j : Vertex := ⟨start.val + i.val, by have := finish.isLt; omega⟩
  have hsum := congrArg (vertexEnd K j) hc
  simp only [map_sum, map_smul, map_zero] at hsum
  rw [Finset.sum_eq_single i] at hsum
  · rw [vertex_after_end K v start j i.val hv rfl] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hz
  · intro l _ hli
    rw [vertex_after_end_of_ne K v start j l.val hv, smul_zero]
    intro he
    apply hli
    apply Fin.ext
    have hh : start.val + i.val = start.val + l.val := he
    omega
  · simp

theorem indecomposable_interval_basis
    (X : ModuleCat (CounterexampleAlgebra K)ᵐᵒᵖ) (hX : IsIndecomposable X)
    [Module K X] [IsScalarTower K (CounterexampleAlgebra K)ᵐᵒᵖ X] :
    ∃ (last : ℕ) (start finish : Vertex) (b : Module.Basis (Fin (last + 1)) K X),
      finish.val = start.val + last ∧ Allowed start finish ∧
      (∀ (i : Fin (last + 1)) (j : Vertex),
        vertexEnd K j (b i) = if j.val = start.val + i.val then b i else 0) ∧
      (∀ i : Fin (last + 1),
        arrowEnd K (b i) = if hi : i.val + 1 < last + 1 then b ⟨i.val + 1, hi⟩ else 0) := by
  obtain ⟨last, start, finish, v, hf, hallow, hv, htop, hnil, hspan⟩ :=
    indecomposable_chain_span K X hX
  let w (i : Fin (last+1)) : X := (arrowEnd K ^ i.val : Module.End K X) v
  have hw : Set.range w = {x | ∃ i ≤ last, (arrowEnd K ^ i : Module.End K X) v = x} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  have hb : ⊤ ≤ Submodule.span K (Set.range w) := by rw [hw, hspan]
  let b := Module.Basis.mk (homogeneous_chain_independent K v start finish last hf hv htop) hb
  refine ⟨last, start, finish, b, hf, hallow, ?_, ?_⟩
  · intro i j
    simp only [b, Module.Basis.mk_apply]
    by_cases h : j.val = start.val + i.val
    · rw [if_pos h, vertex_after_end K v start j i.val hv h]
    · rw [if_neg h, vertex_after_end_of_ne K v start j i.val hv h]
  · intro i
    simp only [b, Module.Basis.mk_apply]
    by_cases hi : i.val + 1 < last + 1
    · rw [dif_pos hi, pow_succ', Module.End.mul_apply]
    · have hlast : i.val = last := by have := i.isLt; omega
      rw [dif_neg hi, hlast, ← Module.End.mul_apply, ← pow_succ', hnil, LinearMap.zero_apply]

end MO300462

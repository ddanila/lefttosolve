import Arrow
import ChainProjection

namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (CounterexampleAlgebra K)ᵐᵒᵖ M]
variable [IsScalarTower K (CounterexampleAlgebra K)ᵐᵒᵖ M]

abbrev vertexEnd (i : Vertex) : Module.End K M :=
  DistribSMul.toLinearMap K M (MulOpposite.op (vertexUnit K i))

abbrev arrowEnd : Module.End K M :=
  DistribSMul.toLinearMap K M (MulOpposite.op (arrowSum K))

theorem arrowEnd_pow (n : ℕ) (x : M) :
    (arrowEnd K ^ n : Module.End K M) x = MulOpposite.op (arrowSum K ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change MulOpposite.op (arrowSum K) • (MulOpposite.op (arrowSum K ^ n) • x) = _
    rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ]

theorem vertex_after_end_of_ne (x : M) (i j : Vertex) (n : ℕ)
    (hx : vertexEnd K i x = x) (h : j.val ≠ i.val + n) :
    vertexEnd K j ((arrowEnd K ^ n : Module.End K M) x) = 0 := by
  rw [arrowEnd_pow]
  exact vertex_after_arrow_of_ne K x i j n hx h

theorem vertex_after_end (x : M) (i j : Vertex) (n : ℕ)
    (hx : vertexEnd K i x = x) (h : j.val = i.val + n) :
    vertexEnd K j ((arrowEnd K ^ n : Module.End K M) x) =
      (arrowEnd K ^ n : Module.End K M) x := by
  let y := (arrowEnd K ^ n : Module.End K M) x
  change vertexEnd K j y = y
  have hs : (∑ k : Vertex, vertexEnd K k y) = y := sum_vertex_smul K y
  conv_rhs => rw [← hs]
  apply Eq.symm
  apply Finset.sum_eq_single j
  · intro k _ hkj
    exact vertex_after_end_of_ne K x i k n hx (fun he => hkj (Fin.ext (he.trans h.symm)))
  · simp

theorem terminal_component (x : M) (i j : Vertex) (n : ℕ)
    (h : j.val = i.val + n) :
    vertexEnd K j ((arrowEnd K ^ n : Module.End K M) (vertexEnd K i x)) =
      vertexEnd K j ((arrowEnd K ^ n : Module.End K M) x) := by
  let F : Module.End K M := (vertexEnd K j).comp (arrowEnd K ^ n)
  change F (vertexEnd K i x) = F x
  have hs : (∑ k : Vertex, vertexEnd K k x) = x := sum_vertex_smul K x
  conv_rhs => rw [← hs, map_sum]
  symm
  apply Finset.sum_eq_single i
  · intro k _ hki
    change vertexEnd K j ((arrowEnd K ^ n : Module.End K M) (vertexEnd K k x)) = 0
    exact vertex_after_end_of_ne K (vertexEnd K k x) k j n
      (vertex_smul_project K x k) (fun he => hki (Fin.ext (by omega)))
  · simp

theorem chainProjection_commutes_vertex (v : M) (start finish : Vertex) (last : ℕ)
    (hv : vertexEnd K start v = v) (hf : finish.val = start.val + last)
    (topCoordinate : M →ₗ[K] K) (i : Vertex) (x : M) :
    let P := chainProjection (arrowEnd K) v last (topCoordinate.comp (vertexEnd K finish))
    P (vertexEnd K i x) = vertexEnd K i (P x) := by
  dsimp only
  simp only [chainProjection_apply, map_sum, map_smul, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases h : i.val = start.val + j
  · rw [vertex_after_end K v start i j hv h,
      terminal_component K x i finish (last-j) (by omega)]
  · rw [vertex_after_end_of_ne K v start i j hv h,
      vertex_after_end_of_ne K (vertexEnd K i x) i finish (last-j)
        (vertex_smul_project K x i) (by omega), map_zero, zero_smul, smul_zero]

theorem exists_module_chain_projection (v : M) (start : Vertex) (last : ℕ)
    (hv : vertexEnd K start v = v)
    (htop : (arrowEnd K ^ last : Module.End K M) v ≠ 0)
    (hnil : (arrowEnd K : Module.End K M) ^ (last + 1) = 0) :
    ∃ P : Module.End (CounterexampleAlgebra K)ᵐᵒᵖ M,
      P * P = P ∧ ∀ x : M,
        x ∈ LinearMap.range P ↔
          x ∈ Submodule.span K {y | ∃ i ≤ last, (arrowEnd K ^ i : Module.End K M) v = y} := by
  obtain ⟨finish, hf⟩ : ∃ j : Vertex, j.val = start.val + last := by
    by_contra! h
    apply htop
    rw [← sum_vertex_smul K ((arrowEnd K ^ last : Module.End K M) v)]
    apply Finset.sum_eq_zero
    intro j _
    exact vertex_after_end_of_ne K v start j last hv (h j)
  obtain ⟨coordinate, htopValue⟩ := Module.Projective.exists_dual_eq_one K htop
  let c : M →ₗ[K] K := coordinate.comp (vertexEnd K finish)
  have hc : c ((arrowEnd K ^ last : Module.End K M) v) = 1 := by
    change coordinate (vertexEnd K finish ((arrowEnd K ^ last : Module.End K M) v)) = 1
    rw [vertex_after_end K v start finish last hv hf, htopValue]
  have hl (j : ℕ) (hj : j < last) : c ((arrowEnd K ^ j : Module.End K M) v) = 0 := by
    change coordinate (vertexEnd K finish ((arrowEnd K ^ j : Module.End K M) v)) = 0
    rw [vertex_after_end_of_ne K v start finish j hv (by omega), map_zero]
  let P := chainProjection (arrowEnd K) v last c
  have hint (a : CounterexampleAlgebra K) (x : M) :
      P (MulOpposite.op a • x) = MulOpposite.op a • P x :=
    map_right_action K P (fun i x =>
      chainProjection_commutes_vertex K v start finish last hv hf coordinate i x)
      (chainProjection_commutes _ _ _ _ hnil) a x
  let Q : Module.End (CounterexampleAlgebra K)ᵐᵒᵖ M :=
    { toFun := P
      map_add' := P.map_add
      map_smul' := fun a x => hint a.unop x }
  refine ⟨Q, ?_, ?_⟩
  · have eq := chainProjection_idempotent (arrowEnd K) v last c hnil hc hl
    ext x
    change (P * P) x = P x
    exact LinearMap.congr_fun eq x
  · intro x
    change x ∈ LinearMap.range P ↔ _
    rw [chainProjection_range _ _ _ _ hnil hc hl]

theorem exists_longest_homogeneous_chain [Nontrivial M] :
    ∃ (last : ℕ) (start : Vertex) (v : M),
      vertexEnd K start v = v ∧ (arrowEnd K ^ last : Module.End K M) v ≠ 0 ∧
        (arrowEnd K : Module.End K M) ^ (last + 1) = 0 := by
  let T : Module.End K M := arrowEnd K
  have cube : T ^ 3 = 0 := by
    ext x
    change (arrowEnd K ^ 3 : Module.End K M) x = 0
    rw [arrowEnd_pow, arrowSum_cube, MulOpposite.op_zero, zero_smul]
  obtain ⟨last, hn, hnil⟩ : ∃ n : ℕ, T ^ n ≠ 0 ∧ T ^ (n + 1) = 0 := by
    by_cases h2 : T ^ 2 = 0
    · by_cases h1 : T = 0
      · exact ⟨0, by simpa using (one_ne_zero : (1 : Module.End K M) ≠ 0), by simpa⟩
      · exact ⟨1, by simpa using h1, h2⟩
    · exact ⟨2, h2, cube⟩
  obtain ⟨x, hx⟩ : ∃ x : M, (T ^ last) x ≠ 0 := by
    by_contra! h
    apply hn
    ext x
    exact h x
  obtain ⟨i, hi⟩ : ∃ i : Vertex, (T ^ last) (vertexEnd K i x) ≠ 0 := by
    by_contra! h
    apply hx
    rw [← sum_vertex_smul K x, map_sum]
    exact Finset.sum_eq_zero (fun i _ => h i)
  exact ⟨last, i, vertexEnd K i x, vertex_smul_project K x i, hi, hnil⟩

end

end MO300462

import VertexProjective

namespace MO300462

universe u

variable (K : Type u) [Field K]
variable {M : Type u} [AddCommGroup M] [Module (OppositeAlgebra K) M]

private theorem vertex_smul_path_of_ne (x : M) {i j q : Vertex} (h : i ≤ j) (hq : j ≠ q) :
    MulOpposite.op (vertexUnit K q) • (MulOpposite.op (imageUnit K i j h) • x) = 0 := by
  rw [← mul_smul, ← MulOpposite.op_mul, imageUnit_mul_of_ne K i j q q h le_rfl hq,
    MulOpposite.op_zero, zero_smul]

set_option maxHeartbeats 800000 in
private theorem scalar_preserves_cutoff (n : ℕ) (x : M)
    (hx : ∀ i : Vertex, i.val < n → MulOpposite.op (vertexUnit K i) • x = 0)
    (a : OppositeAlgebra K) (q : Vertex) (hq : q.val < n) :
    MulOpposite.op (vertexUnit K q) • (a • x) = 0 := by
  obtain ⟨c, hc⟩ := path_expansion K a.unop
  have ha := congrArg MulOpposite.op hc
  change a = _ at ha
  rw [ha]
  simp only [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : Allowed i j
  · rw [pathOrZero, dif_pos h]
    let p := imageUnit K i j h.1
    let r := algebraMap K (CounterexampleAlgebra K) (c i j)
    have hpath : MulOpposite.op (vertexUnit K q) • (MulOpposite.op p • x) = 0 := by
      by_cases hj : j = q
      · have hi : i.val < n := lt_of_le_of_lt h.1 (hj ▸ hq)
        change MulOpposite.op (vertexUnit K q) • (MulOpposite.op (imageUnit K i j h.1) • x) = 0
        rw [← path_smul_source K x h.1, hx i hi, smul_zero, smul_zero]
      · exact vertex_smul_path_of_ne K x h.1 hj
    change MulOpposite.op (vertexUnit K q) • (MulOpposite.op (c i j • p) • x) = 0
    rw [Algebra.smul_def]
    change MulOpposite.op (vertexUnit K q) • (MulOpposite.op (r * p) • x) = 0
    have hr : r * (p * vertexUnit K q) = (p * vertexUnit K q) * r :=
      Algebra.commutes (c i j) (p * vertexUnit K q)
    rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, hr, MulOpposite.op_mul, mul_smul,
      MulOpposite.op_mul, mul_smul, hpath, smul_zero]
  · rw [pathOrZero, dif_neg h, smul_zero, MulOpposite.op_zero, zero_smul, smul_zero]

/-- Vectors whose components below vertex n vanish form a right submodule. -/
def vertexTail (n : ℕ) : Submodule (OppositeAlgebra K) M where
  carrier := {x | ∀ i : Vertex, i.val < n → MulOpposite.op (vertexUnit K i) • x = 0}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' hx hy := fun i hi => by rw [smul_add, hx i hi, hy i hi, add_zero]
  smul_mem' a _ hx := scalar_preserves_cutoff K n _ hx a

theorem vertexTail_mono {m n : ℕ} (h : m ≤ n) :
    (vertexTail K n : Submodule (OppositeAlgebra K) M) ≤ vertexTail K m :=
  fun _ hx i hi => hx i (lt_of_lt_of_le hi h)

theorem vertexTail_zero : (vertexTail K 0 : Submodule (OppositeAlgebra K) M) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _ i h
  omega

theorem vertexTail_seven : (vertexTail K 7 : Submodule (OppositeAlgebra K) M) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  rw [← sum_vertex_smul K x]
  exact Finset.sum_eq_zero fun i _ => hx i i.isLt

abbrev nextVertexTail (q : Vertex) :
    Submodule (OppositeAlgebra K) (vertexTail K q.val : Submodule (OppositeAlgebra K) M) :=
  (vertexTail K (q.val + 1)).comap (vertexTail K q.val).subtype

/-- Each layer of the filtration is supported at its indexing vertex. -/
theorem vertexTail_layer_support (q : Vertex)
    (x : (vertexTail K q.val : Submodule (OppositeAlgebra K) M) ⧸
      (nextVertexTail K q)) :
    MulOpposite.op (vertexUnit K q) • x = x := by
  obtain ⟨y, rfl⟩ := (nextVertexTail K q).mkQ_surjective x
  rw [← map_smul]
  apply (Submodule.Quotient.eq _).mpr
  change ∀ i : Vertex, i.val < q.val + 1 →
    MulOpposite.op (vertexUnit K i) •
      (MulOpposite.op (vertexUnit K q) • y.val - y.val) = 0
  intro i hi
  rw [smul_sub]
  by_cases h : i = q
  · subst i
    rw [vertex_smul_project K, sub_self]
  · have hlt : i.val < q.val := by
      have hne : i.val ≠ q.val := fun he => h (Fin.ext he)
      omega
    rw [vertex_smul_orthogonal K y.val (Ne.symm h), y.property i hlt, sub_zero]

end MO300462

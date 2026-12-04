import PathCoordinates

namespace MO300462

variable (K : Type*) [Field K]

theorem imageUnit_mul_arrow_pow (i j k : Vertex) (hij : i ≤ j) (hjk : j ≤ k)
    (n : ℕ) (hk : k.val = j.val + n) :
    imageUnit K i j hij * arrowSum K ^ n = imageUnit K i k (hij.trans hjk) := by
  rw [arrowSum_pow]
  change toQuotient K (unitMatrix K i j hij) * toQuotient K (band K n) =
    toQuotient K (unitMatrix K i k (hij.trans hjk))
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i j (1 : K) * (band K n).val = Matrix.single i k 1
  ext a b
  by_cases hai : a = i
  · subst a
    rw [Matrix.single_mul_apply_same, one_mul, band_apply, Matrix.single_apply]
    have hiff : b.val = j.val + n ↔ b = k := by
      rw [← hk]
      exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    simp [hiff, eq_comm]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hai]
    exact (Matrix.single_apply_of_row_ne (fun h => hai h.symm) k b (1 : K)).symm

set_option backward.isDefEq.respectTransparency false in
theorem imageUnit_mul_arrow_pow_eq_zero (i j : Vertex) (hij : i ≤ j)
    (n : ℕ) (h : i.val + lengths i ≤ j.val + n) :
    imageUnit K i j hij * arrowSum K ^ n = 0 := by
  rw [arrowSum_pow]
  change toQuotient K (unitMatrix K i j hij) * toQuotient K (band K n) = 0
  rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal, vanishing, TwoSidedIdeal.mem_mk']
  intro a b hab
  change (Matrix.single i j (1 : K) * (band K n).val) a b = 0
  by_cases hai : a = i
  · subst a
    rw [Matrix.single_mul_apply_same, one_mul, band_apply]
    exact if_neg (by have := hab.2; omega)
  · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ hai _

theorem projectivePath_arrow_pow (i : Vertex) (j k : PathIndex i) (n : ℕ)
    (hk : k.val.val = j.val.val + n) :
    (arrowEnd K ^ n : Module.End K (VertexProjective K i)) (projectivePath K i j) =
      projectivePath K i k := by
  rw [arrowEnd_pow]
  apply Subtype.ext
  change MulOpposite.op (arrowSum K ^ n) * MulOpposite.op (imageUnit K i j.val j.property.1) =
    MulOpposite.op (imageUnit K i k.val k.property.1)
  have hjk : j.val ≤ k.val := by change j.val.val ≤ k.val.val; omega
  rw [← MulOpposite.op_mul, imageUnit_mul_arrow_pow K i j.val k.val j.property.1 hjk n hk]

theorem projectivePath_arrow_pow_eq_zero (i : Vertex) (j : PathIndex i) (n : ℕ)
    (h : i.val + lengths i ≤ j.val.val + n) :
    (arrowEnd K ^ n : Module.End K (VertexProjective K i)) (projectivePath K i j) = 0 := by
  rw [arrowEnd_pow]
  apply Subtype.ext
  change MulOpposite.op (arrowSum K ^ n) * MulOpposite.op (imageUnit K i j.val j.property.1) = 0
  rw [← MulOpposite.op_mul, imageUnit_mul_arrow_pow_eq_zero K i j.val j.property.1 n h,
    MulOpposite.op_zero]

end MO300462

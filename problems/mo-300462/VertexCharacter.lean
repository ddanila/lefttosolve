import PathCoordinates

namespace MO300462

universe u

variable (K : Type u) [Field K]

private def triangularDiagonal (q : Vertex) : Tri K →ₐ[K] K where
  toFun A := A.val q q
  map_zero' := rfl
  map_one' := Matrix.one_apply_eq q
  map_add' _ _ := rfl
  map_mul' A B := by
    change (A.val * B.val) q q = A.val q q * B.val q q
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · intro k _ h
      rcases lt_or_gt_of_ne h with h | h
      · rw [A.property q k h, zero_mul]
      · rw [B.property k q h, mul_zero]
    · simp
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_eq]

theorem allowed_self (q : Vertex) : Allowed q q :=
  (show ∀ q : Vertex, Allowed q q by decide) q

/-- The diagonal character of the algebra at one vertex. -/
def vertexCharacter (q : Vertex) : CounterexampleAlgebra K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (vanishing K).asIdeal (triangularDiagonal K q) fun _A h =>
    LinearMap.mem_ker.mp (vanishing_coordinate K q q (allowed_self q) h)

def oppositeVertexCharacter (q : Vertex) : OppositeAlgebra K →ₐ[K] K where
  toFun a := vertexCharacter K q a.unop
  map_zero' := map_zero (vertexCharacter K q)
  map_one' := map_one (vertexCharacter K q)
  map_add' a b := map_add (vertexCharacter K q) a.unop b.unop
  map_mul' a b := by
    change vertexCharacter K q (b.unop * a.unop) = _
    rw [map_mul, mul_comm]
  commutes' c := (vertexCharacter K q).commutes c

theorem vertexCharacter_unit (q : Vertex) : vertexCharacter K q (vertexUnit K q) = 1 := by
  change Matrix.single q q (1 : K) q q = 1
  simp

theorem vertexCharacter_arrow (q : Vertex) : vertexCharacter K q (arrowSum K) = 0 := by
  change (band K 1).val q q = 0
  rw [band_apply, if_neg (by omega)]

private theorem diagonal_corner (q : Vertex) (A : Tri K) :
    unitMatrix K q q le_rfl * A * unitMatrix K q q le_rfl =
      (triangularDiagonal K q A) • unitMatrix K q q le_rfl := by
  apply Subtype.ext
  change Matrix.single q q (1 : K) * A.val * Matrix.single q q 1 =
    A.val q q • Matrix.single q q 1
  rw [Matrix.single_mul_mul_single, Matrix.smul_single, one_mul, mul_one, smul_eq_mul, mul_one]

theorem vertex_corner (q : Vertex) (a : CounterexampleAlgebra K) :
    vertexUnit K q * a * vertexUnit K q = vertexCharacter K q a • vertexUnit K q := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (vanishing K).asIdeal a
  change toQuotient K _ * toQuotient K A * toQuotient K _ =
    triangularDiagonal K q A • toQuotient K _
  rw [← map_mul, ← map_mul, diagonal_corner, map_smul]

set_option maxHeartbeats 800000 in
theorem supported_smul {M : Type u} [AddCommGroup M] [Module K M]
    [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]
    (q : Vertex) (h : ∀ x : M, MulOpposite.op (vertexUnit K q) • x = x)
    (a : OppositeAlgebra K) (x : M) :
    a • x = oppositeVertexCharacter K q a • x := by
  have hc : MulOpposite.op (vertexUnit K q) * a * MulOpposite.op (vertexUnit K q) =
      algebraMap K (OppositeAlgebra K) (oppositeVertexCharacter K q a) *
        MulOpposite.op (vertexUnit K q) := by
    apply MulOpposite.unop_injective
    change vertexUnit K q * (a.unop * vertexUnit K q) =
      vertexUnit K q * algebraMap K (CounterexampleAlgebra K) (vertexCharacter K q a.unop)
    rw [← mul_assoc, vertex_corner, Algebra.smul_def, Algebra.commutes]
  have hx := congrArg (fun r : OppositeAlgebra K => r • x) hc
  change (_ * _ * _) • x = (_ * _) • x at hx
  simpa only [mul_smul, h, algebraMap_smul] using hx

end MO300462

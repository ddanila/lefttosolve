import PathCoordinates

namespace MO300462

variable (K : Type*) [Field K]

theorem allowed_rev (i j : Vertex) : Allowed j.rev i.rev ↔ Allowed i j :=
  (show ∀ i j : Vertex, Allowed j.rev i.rev ↔ Allowed i j by decide) i j

def reverseTri (A : Tri K) : Tri K :=
  ⟨Matrix.of fun i j => A.val j.rev i.rev, by
    intro i j h
    exact A.property j.rev i.rev (Fin.rev_lt_rev.mpr h)⟩

theorem reverseTri_apply (A : Tri K) (i j : Vertex) :
    (reverseTri K A).val i j = A.val j.rev i.rev := rfl

theorem reverseTri_twice (A : Tri K) : reverseTri K (reverseTri K A) = A := by
  apply Subtype.ext
  ext i j
  simp only [reverseTri_apply, Fin.rev_rev]

theorem reverseTri_mul (A B : Tri K) :
    reverseTri K (A * B) = reverseTri K B * reverseTri K A := by
  apply Subtype.ext
  change (reverseTri K (A * B)).val = (reverseTri K B).val * (reverseTri K A).val
  ext i j
  simp only [reverseTri_apply, Subalgebra.coe_mul, Matrix.mul_apply]
  calc
    (∑ k : Vertex, A.val j.rev k * B.val k i.rev) =
        ∑ k : Vertex, A.val j.rev k.rev * B.val k.rev i.rev :=
      (Equiv.sum_comp Fin.revPerm (fun k => A.val j.rev k * B.val k i.rev)).symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem reverseTri_algebraMap (c : K) :
    reverseTri K (algebraMap K (Tri K) c) = algebraMap K (Tri K) c := by
  apply Subtype.ext
  change (reverseTri K (algebraMap K (Tri K) c)).val = algebraMap K (Mat K) c
  ext i j
  rw [reverseTri_apply]
  change (algebraMap K (Mat K) c) j.rev i.rev = _
  simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, eq_comm]

def reverseTriHom : Tri K →ₐ[K] (Tri K)ᵐᵒᵖ where
  toFun A := MulOpposite.op (reverseTri K A)
  map_one' := by
    change MulOpposite.op (reverseTri K 1) = MulOpposite.op 1
    have h := reverseTri_algebraMap K 1
    simp only [map_one] at h
    rw [h]
  map_mul' A B := by rw [reverseTri_mul, MulOpposite.op_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := congrArg MulOpposite.op (reverseTri_algebraMap K c)

set_option backward.isDefEq.respectTransparency false in
theorem reverseTri_mem_vanishing (A : Tri K) (h : A ∈ (vanishing K).asIdeal) :
    reverseTri K A ∈ (vanishing K).asIdeal := by
  rw [TwoSidedIdeal.mem_asIdeal, vanishing, TwoSidedIdeal.mem_mk']
  intro i j hij
  exact LinearMap.mem_ker.mp (vanishing_coordinate K j.rev i.rev ((allowed_rev i j).mpr hij) h)

def reflectionHom : CounterexampleAlgebra K →ₐ[K] (CounterexampleAlgebra K)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (vanishing K).asIdeal
    ((AlgHom.op (toQuotient K)).comp (reverseTriHom K)) (by
      intro A h
      change MulOpposite.op (Ideal.Quotient.mk (vanishing K).asIdeal (reverseTri K A)) = 0
      rw [← MulOpposite.op_zero]
      exact congrArg MulOpposite.op
        ((Ideal.Quotient.eq_zero_iff_mem).mpr (reverseTri_mem_vanishing K A h)))

theorem reflectionHom_mk (A : Tri K) :
    reflectionHom K (toQuotient K A) = MulOpposite.op (toQuotient K (reverseTri K A)) :=
  rfl

theorem reflection_twice (a : CounterexampleAlgebra K) :
    (reflectionHom K ((reflectionHom K a).unop)).unop = a := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (vanishing K).asIdeal a
  change (reflectionHom K ((reflectionHom K (toQuotient K A)).unop)).unop = toQuotient K A
  simp only [reflectionHom_mk, MulOpposite.unop_op, reverseTri_twice]

def reflectionEquiv : CounterexampleAlgebra K ≃ₐ[K] (CounterexampleAlgebra K)ᵐᵒᵖ where
  __ := reflectionHom K
  invFun a := (reflectionHom K a.unop).unop
  left_inv := reflection_twice K
  right_inv a := by
    apply MulOpposite.unop_injective
    exact reflection_twice K a.unop

theorem reverseTri_unit (i j : Vertex) (h : i ≤ j) :
    reverseTri K (unitMatrix K i j h) =
      unitMatrix K j.rev i.rev (Fin.rev_le_rev.mpr h) := by
  apply Subtype.ext
  ext a b
  rw [reverseTri_apply]
  change Matrix.single i j (1 : K) b.rev a.rev = Matrix.single j.rev i.rev 1 a b
  simp only [Matrix.single_apply, ← Fin.rev_eq_iff]
  simp only [and_comm]

theorem reflection_vertex (i : Vertex) :
    reflectionHom K (vertexUnit K i) = MulOpposite.op (vertexUnit K i.rev) := by
  change reflectionHom K (toQuotient K (unitMatrix K i i le_rfl)) = _
  rw [reflectionHom_mk, reverseTri_unit]
  rfl

theorem reflection_arrow : reflectionHom K (arrowSum K) = MulOpposite.op (arrowSum K) := by
  rw [reflectionHom_mk]
  congr 2
  apply Subtype.ext
  ext i j
  rw [reverseTri_apply, band_apply, band_apply]
  have h : i.rev.val = j.rev.val + 1 ↔ j.val = i.val + 1 :=
    (show ∀ i j : Vertex, i.rev.val = j.rev.val + 1 ↔ j.val = i.val + 1 by decide) i j
  simp only [h]

end MO300462

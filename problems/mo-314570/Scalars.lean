import «problems».«mo-314570».Endomorphisms

namespace MO314570

universe u

variable (k : Type u) [Field k]

/-- Commutation with the first diagonal unit and the arrow forces a
triangular matrix to be scalar. -/
theorem oneArrow_eq_scalar_of_commutes (x : OneArrow k)
    (h : ∀ y : OneArrow k, x * y = y * x) :
    x = algebraMap k (OneArrow k) (x.val 0 0) := by
  have hadd := congrArg (fun y : OneArrow k => y.val 0 1) (h (oneArrowUnit k 0 0 (by decide)))
  have hdiag := congrArg (fun y : OneArrow k => y.val 0 1) (h (oneArrowUnit k 0 1 (by decide)))
  simp [oneArrowUnit, Matrix.mul_apply, Fin.sum_univ_two] at hadd hdiag
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.algebraMap_eq_smul_one, ← hadd, hdiag, oneArrow_lower_left_zero]

/-- A field automorphism acts coefficientwise on the triangular ring. -/
def oneArrowCoefficients (f : k ≃+* k) : OneArrow k ≃+* OneArrow k where
  toFun x := ⟨x.val.map f, Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
    change f (x.val i j) = 0
    rw [Matrix.mem_blockTriangularSubalgebra.mp x.property h, map_zero]⟩
  invFun x := ⟨x.val.map f.symm, Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
    change f.symm (x.val i j) = 0
    rw [Matrix.mem_blockTriangularSubalgebra.mp x.property h, map_zero]⟩
  left_inv x := by
    apply Subtype.ext
    ext i j
    exact f.symm_apply_apply (x.val i j)
  right_inv x := by
    apply Subtype.ext
    ext i j
    exact f.apply_symm_apply (x.val i j)
  map_add' x y := by
    apply Subtype.ext
    ext i j
    exact map_add f (x.val i j) (y.val i j)
  map_mul' x y := by
    apply Subtype.ext
    ext i j
    change f ((x.val * y.val) i j) = (x.val.map f * y.val.map f) i j
    simp [Matrix.mul_apply, Matrix.map_apply]

theorem oneArrowCoefficients_scalar (f : k ≃+* k) (a : k) :
    oneArrowCoefficients k f (algebraMap k (OneArrow k) a) =
      algebraMap k (OneArrow k) (f a) := by
  apply Subtype.ext
  ext i j
  simp [oneArrowCoefficients, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  split <;> simp_all

/-- The first diagonal entry is a ring homomorphism on upper triangular
matrices. -/
def oneArrowFirstDiagonal : OneArrow k →+* k where
  toFun x := x.val 0 0
  map_one' := by simp
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.val * y.val) 0 0 = x.val 0 0 * y.val 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero]

/-- Every field embedding of an algebraic closure of a prime field into
itself is onto. -/
theorem primeClosureEnd_bijective (p : ℕ) [Algebra (ZMod p) k]
    [Algebra.IsIntegral (ZMod p) k] [IsAlgClosed k] (f : k →+* k) :
    Function.Bijective f := by
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.IsIntegral.tower_top (algebraMap (ZMod p) k)
  rw [RingHom.ext_zmod (f.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)]
  exact Algebra.IsIntegral.isIntegral

/-- A ring isomorphism to the product can be corrected independently
on each block to respect the coefficient field. -/
noncomputable def twoArrowAlgEquivOfRingEquiv (p : ℕ) [Algebra (ZMod p) k]
    [Algebra.IsIntegral (ZMod p) k] [IsAlgClosed k]
    (R : Type u) [Ring R] [Algebra k R]
    (r : R ≃+* (OneArrow k × OneArrow k)) :
    R ≃ₐ[k] (OneArrow k × OneArrow k) := by
  let A := OneArrow k
  let scalar : k →+* A × A := r.toRingHom.comp (algebraMap k R)
  let f₁ := (oneArrowFirstDiagonal k).comp ((RingHom.fst A A).comp scalar)
  let f₂ := (oneArrowFirstDiagonal k).comp ((RingHom.snd A A).comp scalar)
  have comm (a : k) (y : A × A) : scalar a * y = y * scalar a := by
    obtain ⟨x, rfl⟩ := r.surjective y
    change r (algebraMap k R a) * r x = r x * r (algebraMap k R a)
    rw [← map_mul, ← map_mul, Algebra.commutes]
  have h₁ (a : k) : (scalar a).1 = algebraMap k A (f₁ a) :=
    oneArrow_eq_scalar_of_commutes k _ fun y => congrArg Prod.fst (comm a (y, 0))
  have h₂ (a : k) : (scalar a).2 = algebraMap k A (f₂ a) :=
    oneArrow_eq_scalar_of_commutes k _ fun y => congrArg Prod.snd (comm a (0, y))
  let e₁ := RingEquiv.ofBijective f₁ (primeClosureEnd_bijective k p f₁)
  let e₂ := RingEquiv.ofBijective f₂ (primeClosureEnd_bijective k p f₂)
  let e := RingEquiv.prodCongr (oneArrowCoefficients k e₁.symm) (oneArrowCoefficients k e₂.symm)
  refine { r.trans e with commutes' := fun a => ?_ }
  apply Prod.ext
  · change oneArrowCoefficients k e₁.symm (scalar a).1 = algebraMap k A a
    rw [h₁, oneArrowCoefficients_scalar]
    exact congrArg (algebraMap k A) (e₁.symm_apply_apply a)
  · change oneArrowCoefficients k e₂.symm (scalar a).2 = algebraMap k A a
    rw [h₂, oneArrowCoefficients_scalar]
    exact congrArg (algebraMap k A) (e₂.symm_apply_apply a)

open CategoryTheory CategoryTheory.Limits in
/-- Over an algebraically closed field integral over its prime field,
the derived equivalence determines the basic algebra itself. -/
theorem basicAlgebra_eq_two_triangular (p : ℕ) [Algebra (ZMod p) k]
    [Algebra.IsIntegral (ZMod p) k] [IsAlgClosed k]
    (R : Type u) [Ring R] [Algebra k R]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S)
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Nonempty (R ≃ₐ[k] (OneArrow k × OneArrow k)) := by
  obtain ⟨r⟩ := basicRing_eq_two_triangular R k S hS hDistinct e E
  exact ⟨twoArrowAlgEquivOfRingEquiv k p R r⟩

end MO314570

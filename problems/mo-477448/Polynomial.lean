import Mathlib

namespace MO477448

open MvPolynomial
open scoped BigOperators

/-- Curry a polynomial in two sets of variables, then evaluate its coefficient polynomials. -/
theorem eval_curried {S T K : Type*} [CommSemiring K] (p : MvPolynomial (S ⊕ T) K)
    (x : S → K) (y : T → K) :
    (sumAlgEquiv K S T p).eval₂ (eval y) x = eval (Sum.elim x y) p := by
  let f : MvPolynomial (S ⊕ T) K →+* K :=
    (eval₂Hom (eval y) x).comp (sumAlgEquiv K S T).toRingHom
  have h : f = eval (Sum.elim x y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f]
    · rintro (i | j) <;> simp [f]
  exact DFunLike.congr_fun h p

/-- All right specializations are linear combinations of a fixed finite family of monomials. -/
theorem finite_separation {S T K : Type*} [CommSemiring K] (p : MvPolynomial (S ⊕ T) K) :
    ∃ support : Finset (S →₀ ℕ), ∃ coeffs : (S →₀ ℕ) → MvPolynomial T K,
      ∀ (x : S → K) (y : T → K),
        eval (Sum.elim x y) p =
          ∑ d ∈ support, eval y (coeffs d) * ∏ i ∈ d.support, x i ^ d i := by
  exact ⟨_, _, fun x y => (eval_curried p x y).symm.trans (eval₂_eq _ _ _)⟩

/-- Applying any fixed linear functional to a slice gives a polynomial in the remaining input. -/
theorem linear_functional_on_slice {S T K : Type*} [Field K]
    (p : MvPolynomial (S ⊕ T) K) (l : ((S → K) → K) →ₗ[K] K) :
    ∃ q : MvPolynomial T K, ∀ y, eval y q = l (fun x => eval (Sum.elim x y) p) := by
  obtain ⟨ds, coeffs, h⟩ := finite_separation p
  let monomialFunction (d : S →₀ ℕ) (x : S → K) := ∏ i ∈ d.support, x i ^ d i
  refine ⟨∑ d ∈ ds, coeffs d * C (l (monomialFunction d)), fun y => ?_⟩
  have heq : (fun x => eval (Sum.elim x y) p) =
      ∑ d ∈ ds, eval y (coeffs d) • monomialFunction d := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialFunction]
    exact h x y
  simp only [heq, map_sum, map_mul, eval_C, map_smul, smul_eq_mul]

/-- A polynomial function with a polynomial reciprocal is constant. -/
theorem constant_of_polynomial_inverse {S K : Type*} [Field K] [Infinite K]
    (p q : MvPolynomial S K) (h : ∀ x : S → K, eval x p * eval x q = 1)
    (e : S → K) (he : eval e p = 1) : p = 1 := by
  have hpq : p * q = 1 := by
    apply MvPolynomial.funext
    intro x
    simpa only [map_mul, map_one] using h x
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_iff_exists_inv.mpr ⟨q, hpq⟩)
  rw [hc, eval_C] at he
  simp [hc, he]

/-- The span of all slices of a finite indexed family of polynomials is finite dimensional. -/
theorem finite_slice_span {S T I K : Type*} [Field K] [Fintype I]
    (p : I → MvPolynomial (S ⊕ T) K) :
    FiniteDimensional K (Submodule.span K
      (Set.range fun iy : I × (T → K) => fun x : S → K => eval (Sum.elim x iy.2) (p iy.1))) := by
  classical
  choose support coeffs h using fun i => finite_separation (p i)
  let monomialFunction (d : S →₀ ℕ) (x : S → K) := ∏ i ∈ d.support, x i ^ d i
  let exponents := Finset.univ.biUnion support
  let ambient := Submodule.span K (monomialFunction '' (exponents : Set (S →₀ ℕ)))
  let : FiniteDimensional K ambient :=
    Module.Finite.span_of_finite K (exponents.finite_toSet.image _)
  apply Submodule.finiteDimensional_of_le (S₂ := ambient)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨idx, y⟩, rfl⟩
  have heq : (fun x => eval (Sum.elim x y) (p idx)) =
      ∑ d ∈ support idx, eval y (coeffs idx d) • monomialFunction d := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialFunction]
    exact h idx x y
  change (fun x => eval (Sum.elim x y) (p idx)) ∈ ambient
  rw [heq]
  refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨d, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hd⟩, rfl⟩

/-- The submodule spanned by the right translates of the given functions. -/
def translateSpan {G I K : Type*} [Group G] [Field K] (coord : I → G → K) :
    Submodule K (G → K) :=
  Submodule.span K (Set.range fun ig : I × G => fun x => coord ig.1 (x * ig.2))

private def translate {G K : Type*} [Group G] [Field K] (g : G) :
    (G → K) →ₗ[K] (G → K) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_mem {G I K : Type*} [Group G] [Field K] (coord : I → G → K)
    (g : G) {f : G → K} (hf : f ∈ translateSpan coord) :
    translate g f ∈ translateSpan coord := by
  have h : translateSpan coord ≤ (translateSpan coord).comap (translate g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, h⟩, rfl⟩
    change (fun x => coord i (x * g * h)) ∈ translateSpan coord
    rw [show (fun x => coord i (x * g * h)) = (fun x => coord i (x * (g * h))) by
      simp only [mul_assoc]]
    exact Submodule.subset_span ⟨(i, g * h), rfl⟩
  exact h hf

/-- The right translation action on the translate span, with composition in group order. -/
def translateRepresentation {G I K : Type*} [Group G] [Field K] (coord : I → G → K) :
    G →* Module.End K (translateSpan coord) where
  toFun g :=
    { toFun := fun f => ⟨translate g f, translate_mem coord g f.property⟩
      map_add' := fun f h => Subtype.ext (map_add (translate g) f.val h.val)
      map_smul' := fun r f => Subtype.ext (map_smul (translate g) r f.val) }
  map_one' := by
    ext f x
    change f.val (x * 1) = f.val x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f.val (x * (g * h)) = f.val (x * g * h)
    rw [mul_assoc]

/-- The original functions can be recovered from any matrix of the translate action. -/
theorem recover_from_matrix {G I J K : Type*} [Group G] [Field K] [Fintype J]
    (coord : I → G → K) (b : Module.Basis J K (translateSpan coord)) (i : I) :
    ∃ q : MvPolynomial (J × J) K, ∀ g : G,
      eval (fun jk => b.repr (translateRepresentation coord g (b jk.2)) jk.1) q = coord i g := by
  classical
  let v : translateSpan coord := ⟨coord i, Submodule.subset_span
    ⟨(i, 1), by funext x; simp⟩⟩
  let atOne : translateSpan coord →ₗ[K] K :=
    { toFun := fun f => f.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨∑ j, ∑ k, C (b.repr v j) * (C (atOne (b k)) * X (k, j)), fun g => ?_⟩
  let T := translateRepresentation coord g
  have h (j : J) : atOne (T (b j)) = ∑ k, atOne (b k) * b.repr (T (b j)) k := by
    conv_lhs => rw [← b.sum_repr (T (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  calc
    _ = ∑ j, b.repr v j * ∑ k, atOne (b k) * b.repr (T (b j)) k := by
      simp only [map_sum, map_mul, eval_C, eval_X, Finset.mul_sum, T]
    _ = atOne (T v) := by
      conv_rhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, h]
    _ = coord i g := by
      change coord i (1 * g) = coord i g
      rw [one_mul]

section CoordinateAction

variable {S K : Type*} [Field K] [law : Group (S → K)]

abbrev coordinateSpan (S K : Type*) [Field K] [Group (S → K)] :=
  translateSpan (fun i (x : S → K) => x i)

theorem finite_coordinateSpan [Fintype S] (p : S → MvPolynomial (S ⊕ S) K)
    (hp : ∀ (x y : S → K) i, eval (Sum.elim x y) (p i) = (law.mul x y) i) :
    FiniteDimensional K (coordinateSpan S K) := by
  have heq : (fun iy : S × (S → K) => fun x : S → K => eval (Sum.elim x iy.2) (p iy.1)) =
      (fun iy : S × (S → K) => fun x : S → K => (law.mul x iy.2) iy.1) := by
    funext iy x
    exact hp x iy.2 iy.1
  change FiniteDimensional K (Submodule.span K (Set.range (fun iy : S × (S → K) =>
    fun x => (law.mul x iy.2) iy.1)))
  rw [← heq]
  exact finite_slice_span p

/-- All matrix coefficients of right translation are polynomial in the group element. -/
theorem polynomial_coefficient (p : S → MvPolynomial (S ⊕ S) K)
    (hp : ∀ (x y : S → K) i, eval (Sum.elim x y) (p i) = (law.mul x y) i)
    (l : coordinateSpan S K →ₗ[K] K) (f : coordinateSpan S K) :
    ∃ q : MvPolynomial S K, ∀ g : S → K,
      eval g q = l (translateRepresentation (fun i (x : S → K) => x i) g f) := by
  obtain ⟨L, hL⟩ := l.exists_extend
  have hext (g : S → K) :
      l (translateRepresentation (fun i (x : S → K) => x i) g f) = L (translate g f.val) :=
    (DFunLike.congr_fun hL (translateRepresentation (fun i (x : S → K) => x i) g f)).symm
  simp only [hext]
  obtain ⟨f, hf⟩ := f
  change ∃ q : MvPolynomial S K, ∀ g : S → K, eval g q = L (translate g f)
  refine Submodule.span_induction (p := fun f _ => ∃ q : MvPolynomial S K,
    ∀ g : S → K, eval g q = L (translate g f)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨i, a⟩, rfl⟩
    let r := bind₁ (Sum.elim p fun j => C (a j)) (p i)
    obtain ⟨q, hq⟩ := linear_functional_on_slice r L
    refine ⟨q, fun g => (hq g).trans (congrArg L ?_)⟩
    funext x
    change eval (Sum.elim x g) r = (law.mul (law.mul x g) a) i
    have hh : (fun j => eval (Sum.elim x g) (Sum.elim p (fun j => C (a j)) j)) =
        Sum.elim (law.mul x g) a := by
      funext j
      cases j with
      | inl j => exact hp x g j
      | inr j => simp
    rw [show eval (Sum.elim x g) r = eval (Sum.elim (law.mul x g) a) (p i) by
      change eval₂Hom (RingHom.id K) (Sum.elim x g) (bind₁ _ _) = _
      rw [eval₂Hom_bind₁]
      change eval (fun j => eval (Sum.elim x g) (Sum.elim p (fun j => C (a j)) j)) (p i) = _
      rw [hh]]
    exact hp (law.mul x g) a i
  · exact ⟨0, fun g => by simp⟩
  · rintro f h _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun g => by simp [ha, hb]⟩
  · rintro c f _ ⟨a, ha⟩
    exact ⟨C c * a, fun g => by simp [ha, smul_eq_mul]⟩

end CoordinateAction

end MO477448

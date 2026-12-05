import «problems».«mo-314570».Generator

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u v

section Components

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable {J : Type} [Fintype J] (X : J → C)

/-- With source as row index, categorical composition contracts the
target of one component with the source of the next. -/
theorem end_components_comp (f g : End (⨁ X)) (i j : J) :
    biproduct.components (f ≫ g) i j =
      ∑ l : J, biproduct.components f i l ≫ biproduct.components g l j := by
  classical
  calc
    _ = biproduct.ι X i ≫ f ≫ (𝟙 (⨁ X)) ≫ g ≫ biproduct.π X j := by
      simp [biproduct.components]
    _ = _ := by
      rw [← biproduct.total (f := X)]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, biproduct.components, Category.assoc]

end Components

/-- A fully faithful additive functor induces a ring isomorphism on
each endomorphism ring. -/
noncomputable def endRingEquivOfFullyFaithful
    {C D : Type u} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) (X : C) :
    End X ≃+* End (F.obj X) :=
  { hF.mulEquivEnd X with map_add' := fun x y => F.map_add (f := x) (g := y) }

/-- Endomorphisms of the left regular module are right multiplications. -/
noncomputable def regularModuleEndRingEquiv (R : Type u) [Ring R] :
    Rᵐᵒᵖ ≃+* End (ModuleCat.of R R) := by
  let f : Rᵐᵒᵖ →+* Module.End R R :=
    { toFun := fun x => LinearMap.mulRight R x.unop
      map_one' := by apply LinearMap.ext; intro y; exact mul_one y
      map_zero' := by apply LinearMap.ext; intro y; exact mul_zero y
      map_add' := fun x y => by apply LinearMap.ext; intro z; exact mul_add z x.unop y.unop
      map_mul' := fun x y => by apply LinearMap.ext; intro z; exact mul_assoc z y.unop x.unop |>.symm }
  refine (RingEquiv.ofBijective f ⟨?_, ?_⟩).trans (ModuleCat.endRingEquiv (ModuleCat.of R R)).symm
  · intro x y h
    apply MulOpposite.unop_injective
    simpa [f] using congrArg (fun g : Module.End R R => g 1) h
  · intro g
    refine ⟨MulOpposite.op (g 1), ?_⟩
    apply LinearMap.ext
    intro x
    exact (g.map_smul x (1 : R)).symm.trans (by rw [smul_eq_mul, mul_one])

/-- An ordinary derived equivalence preserves the ring of endomorphisms
of the image of the regular stalk. -/
noncomputable def regularImageEndRingEquiv (R k : Type u) [Ring R] [Field k]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Rᵐᵒᵖ ≃+* End (regularImage R k E) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  have : E.functor.Additive := Functor.additive_of_preservesBinaryBiproducts E.functor
  exact (regularModuleEndRingEquiv R).trans
    ((endRingEquivOfFullyFaithful S (.ofFullyFaithful S) _).trans
      (endRingEquivOfFullyFaithful E.functor (.ofFullyFaithful E.functor) _))

section SingleBlock

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]

/-- Every diagonal component on the line is multiplication by a scalar. -/
theorem arrowLineObject_end_scalar (z : ℤ) (f : End (arrowLineObject k z)) :
    ∃ a : k, f = a • 𝟙 (arrowLineObject k z) := by
  let t := standardArrowLineIndex.symm z
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) t.1
  have : S.Linear k := by
    dsimp [S]
    infer_instance
  change End (S.obj (standardArrowModule k t.2)) at f
  obtain ⟨a, ha⟩ := standardArrowModule_end_scalar k t.2 (S.preimage f)
  refine ⟨a, ?_⟩
  have h := congrArg (fun g : End (standardArrowModule k t.2) => S.map g) ha
  simp only [Functor.map_preimage, Algebra.algebraMap_eq_smul_one, End.one_def] at h
  change f = a • 𝟙 (S.obj (standardArrowModule k t.2))
  rw [h, S.map_smul a, S.map_id]

/-- Any nonzero successor component is a basis for its Hom space. -/
theorem arrowLineObject_successor_scalar (z : ℤ)
    {f : arrowLineObject k z ⟶ arrowLineObject k (z + 1)} (hf : f ≠ 0)
    (g : arrowLineObject k z ⟶ arrowLineObject k (z + 1)) :
    ∃ a : k, g = a • f := by
  obtain ⟨e, he⟩ := arrowLineObject_successor_factor k z f hf g
  obtain ⟨a, rfl⟩ := arrowLineObject_end_scalar k z e
  exact ⟨a, by simpa only [Linear.smul_comp, Category.id_comp] using he.symm⟩

end SingleBlock

section TriangularRing

variable {k : Type u} [Field k]
variable {C : Type v} [Category C] [Preadditive C] [Linear k C]
variable (X : Fin 2 → C) (f : X 1 ⟶ X 0)

private def triangularComponent (x : OneArrow k) (i j : Fin 2) : X i ⟶ X j := by
  refine Fin.cases ?_ (fun l => ?_) i
  · exact Fin.cases (x.val 0 0 • 𝟙 (X 0)) (fun _ => 0) j
  · rw [Fin.eq_zero l]
    refine Fin.cases (x.val 0 1 • f) (fun m => ?_) j
    rw [Fin.eq_zero m]
    exact x.val 1 1 • 𝟙 (X 1)

@[simp] private theorem triangularComponent_zero_zero (x : OneArrow k) :
    triangularComponent X f x 0 0 = x.val 0 0 • 𝟙 (X 0) := rfl

@[simp] private theorem triangularComponent_zero_one (x : OneArrow k) :
    triangularComponent X f x 0 1 = 0 := rfl

@[simp] private theorem triangularComponent_one_zero (x : OneArrow k) :
    triangularComponent X f x 1 0 = x.val 0 1 • f := rfl

@[simp] private theorem triangularComponent_one_one (x : OneArrow k) :
    triangularComponent X f x 1 1 = x.val 1 1 • 𝟙 (X 1) := rfl

private theorem triangularComponent_mul (x y : OneArrow k) (i j : Fin 2) :
    triangularComponent X f (x * y) i j =
      ∑ l : Fin 2, triangularComponent X f y i l ≫ triangularComponent X f x l j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero,
      Linear.smul_comp, Linear.comp_smul, smul_smul, add_smul, mul_comm, add_comm]

variable [HasFiniteBiproducts C]

private theorem components_ext (g h : End (⨁ X))
    (e : ∀ i j, biproduct.components g i j = biproduct.components h i j) : g = h :=
  biproduct.matrixEquiv.injective (funext fun i => funext (e i))

private noncomputable def triangularEndHom : OneArrow k →+* End (⨁ X) where
  toFun x := biproduct.matrix (triangularComponent X f x)
  map_one' := by
    classical
    apply components_ext X
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [biproduct.components, End.one_def]
  map_zero' := by
    apply components_ext X
    intro i j
    fin_cases i <;> fin_cases j <;> simp [biproduct.components]
  map_add' x y := by
    apply components_ext X
    intro i j
    have h : biproduct.components
        (biproduct.matrix (triangularComponent X f x) +
          biproduct.matrix (triangularComponent X f y)) i j =
        triangularComponent X f x i j + triangularComponent X f y i j := by
      simp [biproduct.components, Preadditive.comp_add, Preadditive.add_comp]
    rw [biproduct.matrix_components, h]
    fin_cases i <;> fin_cases j <;> simp [add_smul]
  map_mul' x y := by
    apply components_ext X
    intro i j
    rw [End.mul_def, end_components_comp, biproduct.matrix_components]
    simpa only [biproduct.matrix_components] using triangularComponent_mul X f x y i j

/-- A pair with scalar endomorphisms and a single directed Hom between
the members has the upper triangular matrix ring as its endomorphism ring. -/
noncomputable def triangularEndRingEquiv
    (hId : ∀ i, 𝟙 (X i) ≠ 0)
    (hDiag : ∀ i (g : End (X i)), ∃ a : k, g = a • 𝟙 (X i))
    (hf : f ≠ 0)
    (hForward : ∀ g : X 1 ⟶ X 0, ∃ a : k, g = a • f)
    (hBackward : ∀ g : X 0 ⟶ X 1, g = 0) :
    OneArrow k ≃+* End (⨁ X) := by
  classical
  refine RingEquiv.ofBijective (triangularEndHom X f) ⟨?_, ?_⟩
  · intro x y h
    have hc (i j : Fin 2) : triangularComponent X f x i j =
        triangularComponent X f y i j := by
      have h' := congrArg (fun g : End (⨁ X) => biproduct.components g i j) h
      change biproduct.components (biproduct.matrix (triangularComponent X f x)) i j =
        biproduct.components (biproduct.matrix (triangularComponent X f y)) i j at h'
      simpa only [biproduct.matrix_components] using h'
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact smul_left_injective k (hId 0) (hc 0 0)
    · exact smul_left_injective k hf (hc 1 0)
    · exact (oneArrow_lower_left_zero k x).trans (oneArrow_lower_left_zero k y).symm
    · exact smul_left_injective k (hId 1) (hc 1 1)
  · intro g
    obtain ⟨a, ha⟩ := hDiag 0 (biproduct.components g 0 0)
    obtain ⟨b, hb⟩ := hForward (biproduct.components g 1 0)
    obtain ⟨d, hd⟩ := hDiag 1 (biproduct.components g 1 1)
    let M : Matrix (Fin 2) (Fin 2) k := !![a, b; 0, d]
    have hM : M ∈ OneArrow k := Matrix.mem_blockTriangularSubalgebra.mpr (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [M])
    refine ⟨⟨M, hM⟩, components_ext X _ _ ?_⟩
    intro i j
    change biproduct.components (biproduct.matrix (triangularComponent X f ⟨M, hM⟩)) i j = _
    rw [biproduct.matrix_components]
    fin_cases i <;> fin_cases j <;> simp [M, ha, hb, hd, hBackward]

end TriangularRing

/-- The two adjacent positions on any one of the standard lines give
the same upper triangular endomorphism ring. -/
noncomputable def arrowLinePairEndRingEquiv (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (z : ℤ) :
    OneArrow k ≃+* End (⨁ (![arrowLineObject k (z + 1), arrowLineObject k z] :
      Fin 2 → DerivedCategory (ModuleCat.{u} (OneArrow k)))) := by
  let X : Fin 2 → DerivedCategory (ModuleCat.{u} (OneArrow k)) :=
    ![arrowLineObject k (z + 1), arrowLineObject k z]
  let e := (arrowLineObject_nonzeroHom_iff k z (z + 1)).mpr (Or.inr rfl)
  let f := e.choose
  have hf := e.choose_spec
  have ident (w : ℤ) : 𝟙 (arrowLineObject k w) ≠ 0 := by
    obtain ⟨g, hg⟩ := (arrowLineObject_nonzeroHom_iff k w w).mpr (Or.inl rfl)
    intro h
    exact hg (by rw [← Category.id_comp g, h, zero_comp])
  refine triangularEndRingEquiv X f ?_ ?_ hf
    (arrowLineObject_successor_scalar k z hf) ?_
  · intro i
    fin_cases i
    · exact ident (z + 1)
    · exact ident z
  · intro i g
    fin_cases i
    · exact arrowLineObject_end_scalar k (z + 1) g
    · exact arrowLineObject_end_scalar k z g
  · intro g
    by_contra hg
    have h := (arrowLineObject_nonzeroHom_iff k (z + 1) z).mp ⟨g, hg⟩
    omega

section TwoBlocks

open scoped ZeroObject

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]

local notation "Dₖ" => DerivedCategory (ModuleCat (OneArrow k))

private noncomputable abbrev adjacentPair (z : ℤ) : Fin 2 → Dₖ :=
  ![arrowLineObject k (z + 1), arrowLineObject k z]

private noncomputable abbrev fourLines (a : Bool → ℤ) (q : Bool × Bool) : Dₖ × Dₖ :=
  twoLineObject k q.1 (if q.2 then a q.1 + 1 else a q.1)

private noncomputable def fourLinesBicone (a : Bool → ℤ) : Bicone (fourLines k a) where
  pt := (⨁ adjacentPair k (a false), ⨁ adjacentPair k (a true))
  ι q := by
    rcases q with ⟨b, t⟩
    cases b <;> cases t
    · exact (biproduct.ι (adjacentPair k (a false)) 1, 0)
    · exact (biproduct.ι (adjacentPair k (a false)) 0, 0)
    · exact (0, biproduct.ι (adjacentPair k (a true)) 1)
    · exact (0, biproduct.ι (adjacentPair k (a true)) 0)
  π q := by
    rcases q with ⟨b, t⟩
    cases b <;> cases t
    · exact (biproduct.π _ 1, 0)
    · exact (biproduct.π _ 0, 0)
    · exact (0, biproduct.π _ 1)
    · exact (0, biproduct.π _ 0)
  ι_π i j := by
    rcases i with ⟨b, t⟩
    rcases j with ⟨b', t'⟩
    have hid (Y : Dₖ) : (0 : (0 : Dₖ) ⟶ Y) ≫ 0 = 𝟙 (0 : Dₖ) :=
      (isZero_zero Dₖ).eq_of_src _ _
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := h01.symm
    cases b <;> cases t <;> cases b' <;> cases t' <;>
      simp [fourLines, twoLineObject] <;>
      apply Prod.ext <;>
      dsimp <;>
      first
      | exact biproduct.ι_π_self _ _
      | exact biproduct.ι_π_ne _ h01
      | exact biproduct.ι_π_ne _ h10
      | exact zero_comp
      | exact comp_zero
      | exact hid _

private theorem adjacentPair_total (z : ℤ) :
    biproduct.π (adjacentPair k z) 0 ≫ biproduct.ι (adjacentPair k z) 0 +
      biproduct.π (adjacentPair k z) 1 ≫ biproduct.ι (adjacentPair k z) 1 =
        𝟙 (⨁ adjacentPair k z) := by
  simpa only [Fin.sum_univ_two] using biproduct.total (f := adjacentPair k z)

private theorem pairAdd_fst {X Y : Dₖ × Dₖ} (f g : X ⟶ Y) :
    (f + g).1 = f.1 + g.1 := rfl

private theorem pairAdd_snd {X Y : Dₖ × Dₖ} (f g : X ⟶ Y) :
    (f + g).2 = f.2 + g.2 := rfl

set_option maxHeartbeats 600000 in
/-- In the product category the four summands split into two adjacent
pairs, one in each factor. -/
private noncomputable def fourLinesIsBilimit (a : Bool → ℤ) :
    (fourLinesBicone k a).IsBilimit := by
  let b := fourLinesBicone k a
  have ht : ∑ q : Bool × Bool, b.π q ≫ b.ι q = 𝟙 b.pt := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    apply Prod.ext
    · rw [pairAdd_fst k, pairAdd_fst k, pairAdd_fst k]
      simp [b, fourLinesBicone]
      let A := adjacentPair k (a false)
      change (0 : (⨁ A) ⟶ (⨁ A)) + 0 +
        (biproduct.π A 0 ≫ biproduct.ι A 0 + biproduct.π A 1 ≫ biproduct.ι A 1) = 𝟙 (⨁ A)
      rw [zero_add, zero_add]
      exact adjacentPair_total k (a false)
    · rw [pairAdd_snd k, pairAdd_snd k, pairAdd_snd k]
      simp [b, fourLinesBicone]
      let A := adjacentPair k (a true)
      change (biproduct.π A 0 ≫ biproduct.ι A 0 + biproduct.π A 1 ≫ biproduct.ι A 1) +
        ((0 : (⨁ A) ⟶ (⨁ A)) + 0) = 𝟙 (⨁ A)
      rw [zero_add, add_zero]
      exact adjacentPair_total k (a true)
  exact isBilimitOfTotal b ht

end TwoBlocks

/-- Conjugation by an object isomorphism preserves ring operations. -/
noncomputable def endRingEquivOfIso {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : C} (i : X ≅ Y) : End X ≃+* End Y where
  toFun f := i.inv ≫ f ≫ i.hom
  invFun g := i.hom ≫ g ≫ i.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by
    change i.inv ≫ (f + g) ≫ i.hom = (i.inv ≫ f ≫ i.hom) + (i.inv ≫ g ≫ i.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]
  map_mul' f g := by simp [End.mul_def, Category.assoc]

/-- The two-block witness recovers the ring underlying the regular
module, with the opposite multiplication of left-module endomorphisms. -/
theorem basicRing_op_eq_two_triangular (R k : Type u) [Ring R] [Field k]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S)
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Nonempty (Rᵐᵒᵖ ≃+* (OneArrow k × OneArrow k)) := by
  obtain ⟨a, ⟨h⟩⟩ := regularImage_four_summands R k S hS hDistinct e E
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let X := (⨁ adjacentPair k (a false), ⨁ adjacentPair k (a true))
  let t : regularImage R k E ≅ F.obj X :=
    h ≪≫ (biproduct.uniqueUpToIso _ (isBilimitOfPreserves F (fourLinesIsBilimit k a))).symm
  let p : End X ≃+* End X.1 × End X.2 :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(regularImageEndRingEquiv R k E).trans ((endRingEquivOfIso t).trans
    ((endRingEquivOfFullyFaithful F (.ofFullyFaithful F) X).symm.trans (p.trans
      (RingEquiv.prodCongr (arrowLinePairEndRingEquiv k (a false)).symm
        (arrowLinePairEndRingEquiv k (a true)).symm))))⟩

private def reflectTriangle (k : Type u) [Field k] (x : OneArrow k) : OneArrow k := by
  let M : Matrix (Fin 2) (Fin 2) k := !![x.val 1 1, x.val 0 1; 0, x.val 0 0]
  refine ⟨M, Matrix.mem_blockTriangularSubalgebra.mpr ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [M]

private theorem reflectTriangle_involutive (k : Type u) [Field k] (x : OneArrow k) :
    reflectTriangle k (reflectTriangle k x) = x := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact (oneArrow_lower_left_zero k x).symm
  · rfl

/-- Transposing across the antidiagonal identifies the opposite of the
upper triangular ring with the original upper triangular ring. -/
def oneArrowOpRingEquiv (k : Type u) [Field k] : (OneArrow k)ᵐᵒᵖ ≃+* OneArrow k where
  toFun x := reflectTriangle k x.unop
  invFun x := MulOpposite.op (reflectTriangle k x)
  left_inv x := MulOpposite.unop_injective (reflectTriangle_involutive k x.unop)
  right_inv := reflectTriangle_involutive k
  map_add' x y := by
    change reflectTriangle k (x.unop + y.unop) = reflectTriangle k x.unop + reflectTriangle k y.unop
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (add_zero (0 : k)).symm
    · rfl
  map_mul' x y := by
    change reflectTriangle k (y.unop * x.unop) = reflectTriangle k x.unop * reflectTriangle k y.unop
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflectTriangle, Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero,
        mul_comm, add_comm]

/-- The product of two triangular rings is itself isomorphic to its opposite. -/
def twoArrowOpRingEquiv (k : Type u) [Field k] :
    (OneArrow k × OneArrow k)ᵐᵒᵖ ≃+* (OneArrow k × OneArrow k) := by
  let e : (OneArrow k × OneArrow k)ᵐᵒᵖ ≃+* ((OneArrow k)ᵐᵒᵖ × (OneArrow k)ᵐᵒᵖ) :=
    { toFun := fun x => (MulOpposite.op x.unop.1, MulOpposite.op x.unop.2)
      invFun := fun x => MulOpposite.op (x.1.unop, x.2.unop)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact e.trans (RingEquiv.prodCongr (oneArrowOpRingEquiv k) (oneArrowOpRingEquiv k))

/-- The ordinary derived equivalence and basic-module hypothesis
determine the underlying ring of the witness. -/
theorem basicRing_eq_two_triangular (R k : Type u) [Ring R] [Field k]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S)
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Nonempty (R ≃+* (OneArrow k × OneArrow k)) := by
  obtain ⟨r⟩ := basicRing_op_eq_two_triangular R k S hS hDistinct e E
  exact ⟨(RingEquiv.opOp R).trans ((RingEquiv.op r).trans (twoArrowOpRingEquiv k))⟩

end MO314570

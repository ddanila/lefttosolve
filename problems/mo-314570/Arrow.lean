import Mathlib

namespace MO314570

universe u v

variable {k : Type u} {V W : Type v} [Field k]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Every linear arrow, with no bound on dimension, is equivalent to the
arrow that kills its kernel and identifies its image summand. -/
theorem arrow_split (f : V →ₗ[k] W) :
    ∃ D : Submodule k W,
      ∃ source : (LinearMap.ker f × LinearMap.range f) ≃ₗ[k] V,
        ∃ target : (LinearMap.range f × D) ≃ₗ[k] W,
          ∀ x : LinearMap.ker f × LinearMap.range f, f (source x) = target (x.2, 0) := by
  obtain ⟨C, hC⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨D, hD⟩ := (LinearMap.range f).exists_isCompl
  let src := Submodule.prodEquivOfIsCompl _ _ hC
  let dst := Submodule.prodEquivOfIsCompl _ _ hD
  let g : C →ₗ[k] LinearMap.range f := f.rangeRestrict.comp C.subtype
  have hg (x : C) : (g x : W) = f x := rfl
  have hgi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    apply Subtype.ext
    have hfx : f x = 0 := by
      rw [← hg, hx]
      rfl
    exact (Submodule.disjoint_def.mp hC.disjoint) x hfx x.property
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨v, hv⟩ := y.property
    let x := src.symm v
    have hv' : (x.1 : V) + x.2 = v := src.apply_symm_apply v
    refine ⟨x.2, Subtype.ext ?_⟩
    rw [hg, ← hv, ← hv', map_add, LinearMap.mem_ker.mp x.1.property, zero_add]
  let e := LinearEquiv.ofBijective g ⟨hgi, hgs⟩
  let source := ((LinearEquiv.refl k (LinearMap.ker f)).prodCongr e.symm).trans src
  refine ⟨D, source, dst, ?_⟩
  intro x
  change f ((x.1 : V) + (e.symm x.2 : C)) = (x.2 : W) + 0
  rw [map_add, LinearMap.mem_ker.mp x.1.property, zero_add, add_zero, ← hg]
  exact congrArg Subtype.val (e.apply_symm_apply x.2)

/-- A concrete model for the path algebra of a single arrow. -/
abbrev OneArrow (k : Type*) [Field k] :=
  Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

instance (k : Type*) [Field k] : Module.Finite k (OneArrow k) :=
  FiniteDimensional.of_injective (Subalgebra.val (OneArrow k)).toLinearMap Subtype.val_injective

theorem oneArrow_lower_left_zero (k : Type*) [Field k] (x : OneArrow k) :
    (x : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  have h : Matrix.BlockTriangular (x : Matrix (Fin 2) (Fin 2) k) (id : Fin 2 → Fin 2) :=
    Matrix.mem_blockTriangularSubalgebra.mp x.property
  exact h (show (0 : Fin 2) < 1 by decide)

/-- The upper triangular matrix action on the target and source of an arrow. -/
def arrowAction (f : V →ₗ[k] W) (a : OneArrow k) : Module.End k (W × V) where
  toFun p :=
    let m : Matrix (Fin 2) (Fin 2) k := a
    (m 0 0 • p.1 + m 0 1 • f p.2, m 1 1 • p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
    abel
  map_smul' r p := by
    ext <;> simp [smul_add, smul_smul, mul_comm r]

/-- The arrow action respects matrix multiplication and addition. -/
def arrowActionHom (f : V →ₗ[k] W) : OneArrow k →+* Module.End k (W × V) where
  toFun := arrowAction f
  map_zero' := by
    ext p <;> simp [arrowAction]
  map_one' := by
    ext p <;> simp [arrowAction]
  map_add' a b := by
    ext p <;> simp [arrowAction, add_smul]
  map_mul' a b := by
    have hz := oneArrow_lower_left_zero k b
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 0 0 • p.1 +
          ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 0 1 • f p.2 = _
      simp [Module.End.mul_apply, arrowAction, Matrix.mul_apply, Fin.sum_univ_two, hz, add_smul, smul_add, smul_smul]
      abel
    · change ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 1 1 • p.2 = _
      simp [Module.End.mul_apply, arrowAction, Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero, smul_smul]

/-- The module of an arrow, with the target as the first factor. -/
def arrowModule (f : V →ₗ[k] W) : ModuleCat (OneArrow k) :=
  letI : Module (OneArrow k) (W × V) := Module.compHom _ (arrowActionHom f)
  ModuleCat.of (OneArrow k) (W × V)

theorem arrowAction_intertwine {V' W' : Type v}
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W) (f' : V' →ₗ[k] W')
    (s : V →ₗ[k] V') (t : W →ₗ[k] W') (h : ∀ x, t (f x) = f' (s x))
    (a : OneArrow k) (x : W × V) :
    (t.prodMap s) (arrowAction f a x) = arrowAction f' a ((t.prodMap s) x) := by
  apply Prod.ext <;> simp [arrowAction, h]

open CategoryTheory in
/-- A commuting square induces a module homomorphism. -/
def arrowModuleHom {V' W' : Type v}
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W) (f' : V' →ₗ[k] W')
    (s : V →ₗ[k] V') (t : W →ₗ[k] W') (h : ∀ x, t (f x) = f' (s x)) :
    arrowModule f ⟶ arrowModule f' := by
  letI : Module (OneArrow k) (W × V) := Module.compHom _ (arrowActionHom f)
  letI : Module (OneArrow k) (W' × V') := Module.compHom _ (arrowActionHom f')
  exact ModuleCat.ofHom
    (show (W × V) →ₗ[OneArrow k] (W' × V') from
      { (t.prodMap s).toAddMonoidHom with
        map_smul' := fun a x => arrowAction_intertwine f f' s t h a x })

open CategoryTheory in
/-- An isomorphism of linear arrows induces an isomorphism of their modules. -/
def arrowModuleCongr {V' W' : Type v}
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W) (f' : V' →ₗ[k] W')
    (s : V ≃ₗ[k] V') (t : W ≃ₗ[k] W') (h : ∀ x, t (f x) = f' (s x)) :
    arrowModule f ≅ arrowModule f' := by
  letI : Module (OneArrow k) (W × V) := Module.compHom _ (arrowActionHom f)
  letI : Module (OneArrow k) (W' × V') := Module.compHom _ (arrowActionHom f')
  let e := t.prodCongr s
  exact (show (W × V) ≃ₗ[OneArrow k] (W' × V') from
    { e.toAddEquiv with
      map_smul' := fun a x => arrowAction_intertwine f f' s.toLinearMap t.toLinearMap h a x }).toModuleIso

open CategoryTheory in
/-- The arrow-module normal form consists of the kernel, image, and a
complement to the image, with the identity between the image factors. -/
theorem arrowModule_split (f : V →ₗ[k] W) :
    ∃ D : Submodule k W, Nonempty
      (arrowModule ((LinearMap.inl k (LinearMap.range f) D).comp
        (LinearMap.snd k (LinearMap.ker f) (LinearMap.range f))) ≅ arrowModule f) := by
  obtain ⟨D, source, target, h⟩ := arrow_split f
  refine ⟨D, ⟨arrowModuleCongr _ f source target ?_⟩⟩
  intro x
  exact (h x).symm

/-- The nonzero matrix units permitted by the triangular condition. -/
def oneArrowUnit (k : Type*) [Field k] (i j : Fin 2) (h : i ≤ j) : OneArrow k :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge h) hab⟩

theorem oneArrow_unit_decomposition (k : Type*) [Field k] (x : OneArrow k) :
    x =
      (x : Matrix (Fin 2) (Fin 2) k) 0 0 • oneArrowUnit k 0 0 (by decide) +
      (x : Matrix (Fin 2) (Fin 2) k) 0 1 • oneArrowUnit k 0 1 (by decide) +
      (x : Matrix (Fin 2) (Fin 2) k) 1 1 • oneArrowUnit k 1 1 (by decide) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oneArrowUnit, oneArrow_lower_left_zero]

theorem oneArrow_unit_mul (k : Type*) [Field k] (i j l : Fin 2)
    (hij : i ≤ j) (hjl : j ≤ l) :
    oneArrowUnit k i j hij * oneArrowUnit k j l hjl = oneArrowUnit k i l (hij.trans hjl) := by
  apply Subtype.ext
  change Matrix.single i j (1 : k) * Matrix.single j l 1 = Matrix.single i l 1
  simp [Matrix.single_mul_single_same]

theorem oneArrow_unit_mul_of_ne (k : Type*) [Field k] (i j l m : Fin 2)
    (hij : i ≤ j) (hlm : l ≤ m) (hjl : j ≠ l) :
    oneArrowUnit k i j hij * oneArrowUnit k l m hlm = 0 := by
  apply Subtype.ext
  change Matrix.single i j (1 : k) * Matrix.single l m 1 = 0
  exact Matrix.single_mul_single_of_ne (1 : k) i j l hjl 1

theorem oneArrow_diag_sum (k : Type*) [Field k] :
    oneArrowUnit k 0 0 (by decide) + oneArrowUnit k 1 1 (by decide) = 1 := by
  symm
  simpa using oneArrow_unit_decomposition k 1

section Recover

variable (M : ModuleCat.{v} (OneArrow k))

local instance moduleScalars : Module k M := Module.compHom M (algebraMap k (OneArrow k))

/-- Multiplication by a triangular matrix is linear over the central scalars. -/
def oneArrowActLinear (a : OneArrow k) : M →ₗ[k] M where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' c x := by
    change a • (algebraMap k (OneArrow k) c • x) = algebraMap k (OneArrow k) c • (a • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- The subspace selected by a diagonal matrix unit. -/
def oneArrowPart (i : Fin 2) : Submodule k M :=
  LinearMap.range (oneArrowActLinear M (oneArrowUnit k i i le_rfl))

theorem oneArrowPart_diag (i : Fin 2) (x : oneArrowPart M i) :
    oneArrowUnit k i i le_rfl • (x : M) = (x : M) := by
  obtain ⟨y, hy⟩ := x.property
  change oneArrowUnit k i i le_rfl • y = (x : M) at hy
  rw [← hy, ← mul_smul, oneArrow_unit_mul]

theorem oneArrowPart_cross {i j : Fin 2} (h : i ≠ j) (x : oneArrowPart M j) :
    oneArrowUnit k i i le_rfl • (x : M) = 0 := by
  obtain ⟨y, hy⟩ := x.property
  change oneArrowUnit k j j le_rfl • y = (x : M) at hy
  rw [← hy, ← mul_smul, oneArrow_unit_mul_of_ne _ _ _ _ _ _ _ h, zero_smul]

/-- The off-diagonal matrix unit sends the source subspace into the target. -/
def recoverArrow : oneArrowPart M 1 →ₗ[k] oneArrowPart M 0 :=
  ((oneArrowActLinear M (oneArrowUnit k 0 1 (by decide))).comp
    (oneArrowPart M 1).subtype).codRestrict (oneArrowPart M 0) fun x => by
      refine ⟨oneArrowUnit k 0 1 (by decide) • (x : M), ?_⟩
      change oneArrowUnit k 0 0 le_rfl • (oneArrowUnit k 0 1 (by decide) • (x : M)) =
        oneArrowUnit k 0 1 (by decide) • (x : M)
      rw [← mul_smul, oneArrow_unit_mul]

/-- The complementary diagonal idempotents split the underlying vector space. -/
def oneArrowSplit : (oneArrowPart M 0 × oneArrowPart M 1) ≃ₗ[k] M where
  toFun p := (p.1 : M) + p.2
  invFun x := (⟨_, x, rfl⟩, ⟨_, x, rfl⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change oneArrowUnit k 0 0 le_rfl • ((p.1 : M) + p.2) = (p.1 : M)
      rw [smul_add, oneArrowPart_diag, oneArrowPart_cross M (by decide : (0 : Fin 2) ≠ 1), add_zero]
    · change oneArrowUnit k 1 1 le_rfl • ((p.1 : M) + p.2) = (p.2 : M)
      rw [smul_add, oneArrowPart_diag, oneArrowPart_cross M (by decide : (1 : Fin 2) ≠ 0), zero_add]
  right_inv x := by
    change oneArrowUnit k 0 0 le_rfl • x + oneArrowUnit k 1 1 le_rfl • x = x
    rw [← add_smul, oneArrow_diag_sum, one_smul]
  map_add' p q := by
    change ((p.1 : M) + q.1) + ((p.2 : M) + q.2) =
      ((p.1 : M) + p.2) + ((q.1 : M) + q.2)
    abel
  map_smul' c p := by
    change c • (p.1 : M) + c • (p.2 : M) = c • ((p.1 : M) + p.2)
    rw [smul_add]

private theorem oneArrow_offdiag_target (x : oneArrowPart M 0) :
    oneArrowUnit k 0 1 (by decide) • (x : M) = 0 := by
  obtain ⟨y, hy⟩ := x.property
  change oneArrowUnit k 0 0 le_rfl • y = (x : M) at hy
  rw [← hy, ← mul_smul, oneArrow_unit_mul_of_ne _ _ _ _ _ _ _ (by decide), zero_smul]

private theorem oneArrowSplit_action (a : OneArrow k) (p : oneArrowPart M 0 × oneArrowPart M 1) :
    oneArrowSplit M (arrowAction (recoverArrow M) a p) = a • oneArrowSplit M p := by
  let m : Matrix (Fin 2) (Fin 2) k := a
  change (m 0 0 • (p.1 : M) + m 0 1 • (oneArrowUnit k 0 1 (by decide) • (p.2 : M))) +
    m 1 1 • (p.2 : M) = a • ((p.1 : M) + p.2)
  have scalarAction (c : k) (b : OneArrow k) (x : M) : (c • b) • x = c • (b • x) := by
    change (c • b) • x = algebraMap k (OneArrow k) c • (b • x)
    rw [Algebra.smul_def, mul_smul]
  conv_rhs => rw [oneArrow_unit_decomposition k a]
  rw [add_smul, add_smul, scalarAction, scalarAction, scalarAction]
  simp only [smul_add, oneArrowPart_diag, oneArrowPart_cross M (by decide : (0 : Fin 2) ≠ 1),
    oneArrowPart_cross M (by decide : (1 : Fin 2) ≠ 0), oneArrow_offdiag_target, add_zero, zero_add]
  rfl

open CategoryTheory in
/-- Every triangular-algebra module is the module of its recovered arrow. -/
def recoverArrowIso : arrowModule (recoverArrow M) ≅ M := by
  let P := oneArrowPart M 0 × oneArrowPart M 1
  letI : Module (OneArrow k) P := Module.compHom _ (arrowActionHom (recoverArrow M))
  exact (show P ≃ₗ[OneArrow k] M from
    { (oneArrowSplit M).toAddEquiv with
      map_smul' := fun a p => oneArrowSplit_action M a p }).toModuleIso

open CategoryTheory in
/-- The arrow-module normal form holds for every module over the algebra. -/
theorem oneArrowModule_split :
    ∃ D : Submodule k (oneArrowPart M 0), Nonempty
      (arrowModule ((LinearMap.inl k (LinearMap.range (recoverArrow M)) D).comp
        (LinearMap.snd k (LinearMap.ker (recoverArrow M)) (LinearMap.range (recoverArrow M)))) ≅ M) := by
  obtain ⟨D, ⟨e⟩⟩ := arrowModule_split (recoverArrow M)
  exact ⟨D, ⟨e ≪≫ recoverArrowIso M⟩⟩

end Recover

open CategoryTheory in
/-- In basis coordinates, a module over the one-arrow algebra has three
independent finitely supported coordinates: kernel, image, and cokernel. -/
theorem oneArrowModule_finsupp_split (M : ModuleCat.{max u v} (OneArrow k)) :
    ∃ (I J L : Type (max u v)), Nonempty
      (arrowModule ((LinearMap.inl k (J →₀ k) (L →₀ k)).comp
        (LinearMap.snd k (I →₀ k) (J →₀ k))) ≅ M) := by
  obtain ⟨D, ⟨h⟩⟩ := oneArrowModule_split M
  let U := LinearMap.ker (recoverArrow M)
  let W := LinearMap.range (recoverArrow M)
  let bU := Module.Basis.ofVectorSpace k U
  let bW := Module.Basis.ofVectorSpace k W
  let bD := Module.Basis.ofVectorSpace k D
  refine ⟨_, _, _, ⟨(arrowModuleCongr _ _
    (bU.repr.symm.prodCongr bW.repr.symm)
    (bW.repr.symm.prodCongr bD.repr.symm) ?_) ≪≫ h⟩⟩
  intro x
  change (bW.repr.symm x.2, bD.repr.symm 0) = (bW.repr.symm x.2, 0)
  rw [map_zero]

section Coproduct

open CategoryTheory CategoryTheory.Limits

variable {ι : Type v} {S T : ι → Type v}
  [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]

/-- Forming an arrow module commutes with arbitrary direct sums of arrows. -/
noncomputable def arrowModule_coproduct (f : ∀ i, S i →ₗ[k] T i) :
    arrowModule (DFinsupp.mapRange.linearMap f) ≅ ∐ (fun i => arrowModule (f i)) := by
  classical
  let R := OneArrow k
  let M (i : ι) := arrowModule (f i)
  let N := arrowModule (DFinsupp.mapRange.linearMap f)
  let join (w : Π₀ i, T i) (x : Π₀ i, S i) : Π₀ i, M i :=
    DFinsupp.zipWith (fun _ a b => (a, b)) (fun _ => rfl) w x
  let fst (x : Π₀ i, M i) : Π₀ i, T i :=
    DFinsupp.mapRange (fun _ x => x.1) (fun _ => rfl) x
  let snd (x : Π₀ i, M i) : Π₀ i, S i :=
    DFinsupp.mapRange (fun _ x => x.2) (fun _ => rfl) x
  have hj (w x i) : join w x i = (w i, x i) := rfl
  have hfst (x i) : fst x i = (x i).1 := rfl
  have hsnd (x i) : snd x i = (x i).2 := rfl
  let e : N ≃ₗ[R] (Π₀ i, M i) :=
    { toFun := fun x => join x.1 x.2
      invFun := fun x => (fst x, snd x)
      left_inv := by
        intro x
        apply Prod.ext <;> apply DFinsupp.ext <;> intro i
        · exact congrArg Prod.fst (hj x.1 x.2 i)
        · exact congrArg Prod.snd (hj x.1 x.2 i)
      right_inv := by
        intro x
        apply DFinsupp.ext
        intro i
        exact (hj _ _ _).trans (Prod.ext (hfst x i) (hsnd x i))
      map_add' := by
        intro x y
        apply DFinsupp.ext
        intro i
        exact (hj _ _ _).trans (rfl.trans (congrArg₂ (· + ·) (hj x.1 x.2 i) (hj y.1 y.2 i)).symm)
      map_smul' := by
        intro a x
        apply DFinsupp.ext
        intro i
        rw [DFinsupp.smul_apply, hj, hj]
        rfl }
  exact e.toModuleIso ≪≫ (ModuleCat.coprodIsoDirectSum M).symm

/-- The arrow on finitely supported coordinates is the coproduct of
copies of the original arrow module. -/
noncomputable def arrowModule_finsupp_coproduct (f : V →ₗ[k] W) :
    arrowModule (Finsupp.mapRange.linearMap f : (ι →₀ V) →ₗ[k] (ι →₀ W)) ≅
      ∐ (fun _ : ι => arrowModule f) := by
  classical
  refine arrowModuleCongr _ _
    (finsuppLEquivDirectSum k V ι) (finsuppLEquivDirectSum k W ι) ?_ ≪≫
      arrowModule_coproduct (fun _ : ι => f)
  intro x
  apply DFinsupp.ext
  intro i
  simp [finsuppLEquivDirectSum_apply]
  rfl

/-- The arrow in normal form is the finite product of its kernel,
identity, and cokernel arrows. -/
noncomputable def arrowModule_normalFormProduct
    {U L H : Type v}
    [AddCommGroup U] [Module k U] [AddCommGroup L] [Module k L]
    [AddCommGroup H] [Module k H] :
    arrowModule ((LinearMap.inl k L H).comp (LinearMap.snd k U L)) ≅
      ModuleCat.of (OneArrow k)
        (arrowModule (0 : U →ₗ[k] PUnit.{v+1}) ×
          arrowModule (LinearMap.id : L →ₗ[k] L) ×
          arrowModule (0 : PUnit.{v+1} →ₗ[k] H)) := by
  let R := OneArrow k
  let f := (LinearMap.inl k L H).comp (LinearMap.snd k U L)
  let A := arrowModule (0 : U →ₗ[k] PUnit.{v+1})
  let B := arrowModule (LinearMap.id : L →ₗ[k] L)
  let D := arrowModule (0 : PUnit.{v+1} →ₗ[k] H)
  let e : arrowModule f ≃ₗ[R] A × B × D :=
    { toFun := fun x => ((PUnit.unit, x.2.1), (x.1.1, x.2.2), (x.1.2, PUnit.unit))
      invFun := fun x => ((x.2.1.1, x.2.2.1), (x.1.2, x.2.1.2))
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨⟩, _⟩, ⟨_, _⟩, ⟨_, ⟨⟩⟩⟩
        rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a x
        change ((PUnit.unit, ((a : Matrix (Fin 2) (Fin 2) k) 1 1) • x.2.1),
          (((a : Matrix (Fin 2) (Fin 2) k) 0 0) • x.1.1 +
            ((a : Matrix (Fin 2) (Fin 2) k) 0 1) • x.2.2,
            ((a : Matrix (Fin 2) (Fin 2) k) 1 1) • x.2.2),
          (((a : Matrix (Fin 2) (Fin 2) k) 0 0) • x.1.2 +
            ((a : Matrix (Fin 2) (Fin 2) k) 0 1) • (0 : H), PUnit.unit)) = _
        rfl }
  exact e.toModuleIso

end Coproduct

theorem arrowAction_scalar (f : V →ₗ[k] W) (c : k) (p : W × V) :
    arrowAction f (algebraMap k (OneArrow k) c) p = c • p := by
  apply Prod.ext <;> simp [arrowAction, Algebra.algebraMap_eq_smul_one]

theorem arrowAction_unit_target (f : V →ₗ[k] W) (p : W × V) :
    arrowAction f (oneArrowUnit k 0 0 le_rfl) p = (p.1, 0) := by
  apply Prod.ext <;> simp [arrowAction, oneArrowUnit]

theorem arrowAction_unit_source (f : V →ₗ[k] W) (p : W × V) :
    arrowAction f (oneArrowUnit k 1 1 le_rfl) p = (0, p.2) := by
  apply Prod.ext <;> simp [arrowAction, oneArrowUnit]

theorem arrowAction_unit_arrow (f : V →ₗ[k] W) (p : W × V) :
    arrowAction f (oneArrowUnit k 0 1 (by decide)) p = (f p.2, 0) := by
  apply Prod.ext <;> simp [arrowAction, oneArrowUnit]

section Morphisms

open CategoryTheory

variable {V' W' : Type v} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
variable {f : V →ₗ[k] W} {f' : V' →ₗ[k] W'}

theorem arrowModule_map_action (g : arrowModule f ⟶ arrowModule f') (a : OneArrow k) (p : W × V) :
    g (arrowAction f a p) = arrowAction f' a (g p) :=
  g.hom.map_smul a p

def arrowModule_underlyingLinear (g : arrowModule f ⟶ arrowModule f') : (W × V) →ₗ[k] (W' × V') where
  toFun := g
  map_add' := g.hom.map_add
  map_smul' c p := by
    let G : W × V → W' × V' := g
    change G (c • p) = c • G p
    have H : G (arrowAction f (algebraMap k (OneArrow k) c) p) =
        arrowAction f' (algebraMap k (OneArrow k) c) (G p) :=
      arrowModule_map_action g (algebraMap k (OneArrow k) c) p
    simpa only [arrowAction_scalar] using H

/-- Every homomorphism of arrow modules is determined by a commuting square. -/
theorem arrowModuleHom_exists (g : arrowModule f ⟶ arrowModule f') :
    ∃ (s : V →ₗ[k] V') (t : W →ₗ[k] W') (h : ∀ x, t (f x) = f' (s x)),
      g = arrowModuleHom f f' s t h := by
  let G := arrowModule_underlyingLinear g
  let s := (LinearMap.snd k W' V').comp (G.comp (LinearMap.inr k W V))
  let t := (LinearMap.fst k W' V').comp (G.comp (LinearMap.inl k W V))
  have hact (a : OneArrow k) (p : W × V) :
      G (arrowAction f a p) = arrowAction f' a (G p) :=
    arrowModule_map_action g a p
  have hs (x : V) : G (0, x) = (0, s x) := by
    change G (0, x) = (0, (G (0, x)).2)
    simpa only [arrowAction_unit_source] using hact (oneArrowUnit k 1 1 le_rfl) (0, x)
  have ht (x : W) : G (x, 0) = (t x, 0) := by
    change G (x, 0) = ((G (x, 0)).1, 0)
    simpa only [arrowAction_unit_target] using hact (oneArrowUnit k 0 0 le_rfl) (x, 0)
  have h (x : V) : t (f x) = f' (s x) := by
    have H := hact (oneArrowUnit k 0 1 (by decide)) (0, x)
    simp only [arrowAction_unit_arrow, ht, hs] at H
    exact congrArg Prod.fst H
  refine ⟨s, t, h, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change G p = (t p.1, s p.2)
  calc
    G p = G ((p.1, 0) + (0, p.2)) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    _ = G (p.1, 0) + G (0, p.2) := G.map_add _ _
    _ = _ := by simp only [ht, hs, Prod.mk_add_mk, add_zero, zero_add]

theorem arrowModuleHom_eq_zero_iff (s : V →ₗ[k] V') (t : W →ₗ[k] W')
    (h : ∀ x, t (f x) = f' (s x)) :
    arrowModuleHom f f' s t h = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro he
    constructor
    · apply LinearMap.ext
      intro x
      exact congrArg (fun g : arrowModule f ⟶ arrowModule f' => (g (0, x) : W' × V').2) he
    · apply LinearMap.ext
      intro x
      exact congrArg (fun g : arrowModule f ⟶ arrowModule f' => (g (x, 0) : W' × V').1) he
  · rintro ⟨rfl, rfl⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end Morphisms

open CategoryTheory in
/-- An injective arrow gives a projective module. The correction to the
target lift is obtained by splitting the injective arrow over the field. -/
theorem arrowModule_projective_of_injective (f : V →ₗ[k] W) (hf : Function.Injective f) :
    Projective (arrowModule f) := by
  constructor
  intro E X g e he
  let iE := recoverArrowIso E
  let iX := recoverArrowIso X
  let e' := iE.hom ≫ e ≫ iX.inv
  let g' := g ≫ iX.inv
  have he' : Epi e' := by dsimp [e']; infer_instance
  obtain ⟨s, t, hst, heq⟩ := arrowModuleHom_exists e'
  obtain ⟨u, w, huw, hgq⟩ := arrowModuleHom_exists g'
  have hsurj := (ModuleCat.epi_iff_surjective e').mp he'
  rw [heq] at hsurj
  have hS : Function.Surjective s := by
    intro x
    obtain ⟨p, hp⟩ := hsurj (0, x)
    exact ⟨p.2, congrArg Prod.snd hp⟩
  have hT : Function.Surjective t := by
    intro x
    obtain ⟨p, hp⟩ := hsurj (x, 0)
    exact ⟨p.1, congrArg Prod.fst hp⟩
  obtain ⟨u₀, hu₀⟩ := hS.surjective_linearMapComp_left u
  obtain ⟨w₀, hw₀⟩ := hT.surjective_linearMapComp_left w
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have heS (x : V) : s (u₀ x) = u x := LinearMap.congr_fun hu₀ x
  have heT (x : W) : t (w₀ x) = w x := LinearMap.congr_fun hw₀ x
  have hlf (x : V) : l (f x) = x := LinearMap.congr_fun hl x
  let w' := w₀ + (((recoverArrow E).comp u₀ - w₀.comp f).comp l)
  have hsquare (x : V) : w' (f x) = recoverArrow E (u₀ x) := by
    change w₀ (f x) + (recoverArrow E (u₀ (l (f x))) - w₀ (f (l (f x)))) = _
    rw [hlf]
    abel
  have htarget (x : W) : t (w' x) = w x := by
    change t (w₀ x + (recoverArrow E (u₀ (l x)) - w₀ (f (l x)))) = _
    rw [map_add, map_sub, heT, hst, heS, heT, ← huw, sub_self, add_zero]
  let g₀ := arrowModuleHom f (recoverArrow E) u₀ w' hsquare
  have hcomp : g₀ ≫ e' = g' := by
    rw [heq, hgq]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change (t (w' p.1), s (u₀ p.2)) = (w p.1, u p.2)
    rw [htarget, heS]
  refine ⟨g₀ ≫ iE.hom, (cancel_mono iX.inv).mp ?_⟩
  simpa only [e', g', Category.assoc] using hcomp

section Resolution

open CategoryTheory

/-- An arrow with zero source. -/
abbrev zeroSource (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] :=
  arrowModule (0 : PUnit.{v+1} →ₗ[k] V)

def arrowResolutionIn (f : V →ₗ[k] W) :
    zeroSource k V ⟶ arrowModule (LinearMap.inl k V W) :=
  arrowModuleHom _ _ 0 ((LinearMap.id : V →ₗ[k] V).prod (-f)) (by simp)

def arrowResolutionOut (f : V →ₗ[k] W) :
    arrowModule (LinearMap.inl k V W) ⟶ arrowModule f :=
  arrowModuleHom _ _ LinearMap.id (f.coprod LinearMap.id) (by simp)

def arrowResolution (f : V →ₗ[k] W) : ShortComplex (ModuleCat (OneArrow k)) :=
  ShortComplex.mk (arrowResolutionIn f) (arrowResolutionOut f) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f x.1 + -f x.1, (0 : V)) = (0, 0)
    simp)

theorem arrowResolution_shortExact (f : V →ₗ[k] W) : (arrowResolution f).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (arrowResolution f)).mpr
    intro p
    change (f p.1.1 + p.1.2, p.2) = (0, 0) ↔
      ∃ z : V × PUnit.{v+1}, ((z.1, -f z.1), (0 : V)) = p
    constructor
    · intro he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change f p.1.1 + p.1.2 = 0 at h₁
      change p.2 = 0 at h₂
      refine ⟨(p.1.1, PUnit.unit), Prod.ext (Prod.ext rfl ?_) h₂.symm⟩
      exact (eq_neg_of_add_eq_zero_right h₁).symm
    · rintro ⟨z, rfl⟩
      simp
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y he
    change ((x.1, -f x.1), (0 : V)) = ((y.1, -f y.1), (0 : V)) at he
    exact Prod.ext (congrArg (fun z : (V × W) × V => z.1.1) he) (Subsingleton.elim _ _)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    refine ⟨((0, x.1), x.2), ?_⟩
    change (f 0 + x.1, x.2) = x
    rw [map_zero, zero_add]
    rfl

theorem arrowResolution_projective (f : V →ₗ[k] W) :
    Projective (arrowResolution f).X₁ ∧ Projective (arrowResolution f).X₂ := by
  constructor
  · exact arrowModule_projective_of_injective (0 : PUnit.{v+1} →ₗ[k] V)
      (fun _ _ _ => Subsingleton.elim _ _)
  · exact arrowModule_projective_of_injective (LinearMap.inl k V W) LinearMap.inl_injective

/-- All modules over the one-arrow algebra have projective dimension at most one. -/
theorem oneArrowModule_projective_resolution (M : ModuleCat.{v} (OneArrow k)) :
    ∃ (P₀ P₁ : ModuleCat.{v} (OneArrow k)) (i : P₁ ⟶ P₀) (p : P₀ ⟶ M) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact := by
  let S := arrowResolution (recoverArrow M)
  let e : S.X₃ ≅ M := recoverArrowIso M
  have hz : S.f ≫ (S.g ≫ e.hom) = 0 := by
    rw [← Category.assoc, S.zero]
    simp
  let T := ShortComplex.mk S.f (S.g ≫ e.hom) hz
  have hIso : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    (by change 𝟙 _ ≫ S.f = S.f ≫ 𝟙 _; simp)
    (by change 𝟙 _ ≫ (S.g ≫ e.hom) = S.g ≫ e.hom; simp)
  have hp := arrowResolution_projective (recoverArrow M)
  exact ⟨S.X₂, S.X₁, S.f, S.g ≫ e.hom, hz, hp.2, hp.1,
    ShortComplex.shortExact_of_iso hIso (arrowResolution_shortExact (recoverArrow M))⟩

end Resolution

section StandardModules

open CategoryTheory

variable (k : Type u) [Field k]

abbrev arrowTargetSimple : ModuleCat.{u} (OneArrow k) := zeroSource k k

abbrev arrowIdentity : ModuleCat.{u} (OneArrow k) :=
  arrowModule (LinearMap.id : k →ₗ[k] k)

abbrev arrowSourceSimple : ModuleCat.{u} (OneArrow k) :=
  arrowModule (0 : k →ₗ[k] PUnit.{u+1})

open CategoryTheory.Limits in
/-- Each of the three coordinates of a module is a coproduct of copies
of the corresponding standard module. -/
theorem oneArrowModule_standardCoproductFactors (M : ModuleCat.{u} (OneArrow k)) :
    ∃ (I J L : Type u), Nonempty (M ≅ ModuleCat.of (OneArrow k)
      ((↑(∐ (fun _ : I => arrowSourceSimple k) : ModuleCat (OneArrow k))) ×
        (↑(∐ (fun _ : J => arrowIdentity k) : ModuleCat (OneArrow k))) ×
        (↑(∐ (fun _ : L => arrowTargetSimple k) : ModuleCat (OneArrow k))))) := by
  classical
  obtain ⟨I, J, L, ⟨h⟩⟩ := oneArrowModule_finsupp_split M
  let eZero (X : Type u) : PUnit.{u+1} ≃ₗ[k] (X →₀ PUnit.{u+1}) :=
    LinearEquiv.ofBijective 0 ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, by ext⟩⟩
  let eI : arrowModule (0 : (I →₀ k) →ₗ[k] PUnit.{u+1}) ≅
      ∐ (fun _ : I => arrowSourceSimple k) :=
    arrowModuleCongr _ _ (LinearEquiv.refl _ _) (eZero I)
      (by intro x; ext) ≪≫
      arrowModule_finsupp_coproduct (ι := I) (0 : k →ₗ[k] PUnit.{u+1})
  let eJ : arrowModule (LinearMap.id : (J →₀ k) →ₗ[k] (J →₀ k)) ≅
      ∐ (fun _ : J => arrowIdentity k) := by
    simpa only [Finsupp.mapRange.linearMap_id] using
      arrowModule_finsupp_coproduct (ι := J) (LinearMap.id : k →ₗ[k] k)
  let eL : arrowModule (0 : PUnit.{u+1} →ₗ[k] (L →₀ k)) ≅
      ∐ (fun _ : L => arrowTargetSimple k) :=
    arrowModuleCongr _ _ (eZero L) (LinearEquiv.refl _ _)
      (by intro x; ext i; rfl) ≪≫
      arrowModule_finsupp_coproduct (ι := L) (0 : PUnit.{u+1} →ₗ[k] k)
  exact ⟨I, J, L, ⟨h.symm ≪≫ arrowModule_normalFormProduct ≪≫
    (eI.toLinearEquiv.prodCongr (eJ.toLinearEquiv.prodCongr eL.toLinearEquiv)).toModuleIso⟩⟩

open CategoryTheory.Limits in
/-- The concrete product of two modules is their binary coproduct. -/
noncomputable def moduleProductIsoCoprod {R : Type u} [Ring R]
    (X Y : ModuleCat.{v} R) : ModuleCat.of R (X × Y) ≅ X ⨿ Y := by
  let l := ModuleCat.ofHom (LinearMap.inl R X Y)
  let r := ModuleCat.ofHom (LinearMap.inr R X Y)
  refine (colimit.isoColimitCocone ⟨BinaryCofan.mk l r, BinaryCofan.isColimitMk
    (fun s => ModuleCat.ofHom (s.inl.hom.coprod s.inr.hom)) ?_ ?_ ?_⟩).symm
  · intro s
    apply ModuleCat.hom_ext
    exact LinearMap.coprod_inl _ _
  · intro s
    apply ModuleCat.hom_ext
    exact LinearMap.coprod_inr _ _
  · intro s m hl hr
    apply ModuleCat.hom_ext
    apply LinearMap.prod_ext
    · exact (congrArg ModuleCat.Hom.hom hl).trans (LinearMap.coprod_inl _ _).symm
    · exact (congrArg ModuleCat.Hom.hom hr).trans (LinearMap.coprod_inr _ _).symm

/-- Put two families on the two summands of their index type. -/
abbrev sumFamily {I J A : Type*} (X : I → A) (Y : J → A) : I ⊕ J → A :=
  @Sum.rec I J (fun _ => A) X Y

open CategoryTheory.Limits in
/-- A coproduct indexed by a sum is the binary coproduct of the two
coproducts indexed by its summands. -/
noncomputable def coproductSumIso {C : Type u} [Category.{v} C]
    {I J : Type*} (X : I → C) (Y : J → C) [HasCoproduct X] [HasCoproduct Y]
    [HasCoproduct (sumFamily X Y)] [HasBinaryCoproduct (∐ X) (∐ Y)] :
    (∐ X) ⨿ (∐ Y) ≅ ∐ (sumFamily X Y) where
  hom := coprod.desc
    (Sigma.desc (fun i => Sigma.ι (sumFamily X Y) (Sum.inl i)))
    (Sigma.desc (fun j => Sigma.ι (sumFamily X Y) (Sum.inr j)))
  inv := Sigma.desc fun i => match i with
    | .inl j => Sigma.ι X j ≫ coprod.inl
    | .inr j => Sigma.ι Y j ≫ coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext
    · apply Sigma.hom_ext
      intro i
      simp only [Category.comp_id, coprod.inl_desc_assoc]
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
    · apply Sigma.hom_ext
      intro j
      simp only [Category.comp_id, coprod.inr_desc_assoc]
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
  inv_hom_id := by
    apply Sigma.hom_ext
    rintro (i | j)
    · simp only [Category.comp_id, Sigma.ι_desc_assoc]
      rw [Category.assoc, coprod.inl_desc, Sigma.ι_desc]
    · simp only [Category.comp_id, Sigma.ι_desc_assoc]
      rw [Category.assoc, coprod.inr_desc, Sigma.ι_desc]

open CategoryTheory.Limits in
/-- Every module over the one-arrow algebra is a single coproduct of
copies of the three standard modules, with no bound on multiplicities. -/
theorem oneArrowModule_standardCoproduct (M : ModuleCat.{u} (OneArrow k)) :
    ∃ (I J L : Type u), Nonempty (M ≅ ∐ (sumFamily
      (fun _ : I => arrowSourceSimple k) (sumFamily
        (fun _ : J => arrowIdentity k) (fun _ : L => arrowTargetSimple k)))) := by
  obtain ⟨I, J, L, ⟨h⟩⟩ := oneArrowModule_standardCoproductFactors k M
  let X : I → ModuleCat (OneArrow k) := fun _ => arrowSourceSimple k
  let Y : J → ModuleCat (OneArrow k) := fun _ => arrowIdentity k
  let Z : L → ModuleCat (OneArrow k) := fun _ => arrowTargetSimple k
  let b := moduleProductIsoCoprod (∐ Y) (∐ Z)
  refine ⟨I, J, L, ⟨h ≪≫ moduleProductIsoCoprod (∐ X) (ModuleCat.of (OneArrow k)
      (↑(∐ Y : ModuleCat (OneArrow k)) × ↑(∐ Z : ModuleCat (OneArrow k)))) ≪≫
    coprod.mapIso (Iso.refl _) (b ≪≫ coproductSumIso Y Z) ≪≫
    coproductSumIso X (sumFamily Y Z)⟩⟩

open CategoryTheory.Limits in
/-- A nonzero coproduct in an abelian category has a summand which
splits off as a binary biproduct. -/
theorem coproduct_hasSummand {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type*} (S : I → C) [HasCoproduct S] (h : ¬IsZero (∐ S)) :
    ∃ i T, Nonempty ((∐ S) ≅ S i ⊞ T) := by
  classical
  have hI : Nonempty I := by
    by_contra! hI
    apply h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    exact fun i => (hI.false i).elim
  obtain ⟨i⟩ := hI
  let s := Sigma.ι S i
  let p : (∐ S) ⟶ S i := Sigma.desc fun j => if e : j = i then eqToHom (congrArg S e) else 0
  have hs : s ≫ p = 𝟙 (S i) := by
    simp [s, p]
  let K := ShortComplex.kernelSequence p
  have hK : K.Exact := ShortComplex.kernelSequence_exact p
  let E := ShortComplex.Splitting.ofExactOfSection K hK s hs (by dsimp [K]; infer_instance)
  exact ⟨i, kernel p, ⟨E.isoBinaryBiproduct ≪≫ biprod.braiding _ _⟩⟩

open CategoryTheory.Limits in
/-- Every nonzero module has one of the three standard modules as a
direct summand. -/
theorem oneArrowModule_hasStandardSummand (M : ModuleCat.{u} (OneArrow k))
    (hM : ¬IsZero M) :
    ∃ T : ModuleCat.{u} (OneArrow k),
      Nonempty (M ≅ arrowSourceSimple k ⊞ T) ∨
      Nonempty (M ≅ arrowIdentity k ⊞ T) ∨
      Nonempty (M ≅ arrowTargetSimple k ⊞ T) := by
  obtain ⟨I, J, L, ⟨e⟩⟩ := oneArrowModule_standardCoproduct k M
  obtain ⟨i, T, ⟨f⟩⟩ := coproduct_hasSummand _
    (fun h => hM (h.of_iso e))
  refine ⟨T, ?_⟩
  rcases i with i | (j | l)
  · exact Or.inl ⟨e ≪≫ f⟩
  · exact Or.inr (Or.inl ⟨e ≪≫ f⟩)
  · exact Or.inr (Or.inr ⟨e ≪≫ f⟩)

def targetToIdentity : arrowTargetSimple k ⟶ arrowIdentity k :=
  arrowModuleHom _ _ 0 LinearMap.id (by simp)

def identityToSource : arrowIdentity k ⟶ arrowSourceSimple k :=
  arrowModuleHom _ _ LinearMap.id 0 (by simp)

theorem targetToIdentity_ne_zero : targetToIdentity k ≠ 0 := by
  intro h
  have he := ((arrowModuleHom_eq_zero_iff _ _ _).mp h).2
  exact one_ne_zero (LinearMap.congr_fun he (1 : k))

theorem identityToSource_ne_zero : identityToSource k ≠ 0 := by
  intro h
  have he := ((arrowModuleHom_eq_zero_iff _ _ _).mp h).1
  exact one_ne_zero (LinearMap.congr_fun he (1 : k))

open CategoryTheory.Limits in
/-- The standard arrow modules in the order of the nonzero Hom arrows. -/
def standardArrowModule (i : Fin 3) : ModuleCat.{u} (OneArrow k) :=
  ![arrowTargetSimple k, arrowIdentity k, arrowSourceSimple k] i

open CategoryTheory.Limits in
theorem standardArrowModule_not_isZero (i : Fin 3) : ¬IsZero (standardArrowModule k i) := by
  intro h
  fin_cases i
  · exact targetToIdentity_ne_zero k (h.eq_of_src _ _)
  · exact targetToIdentity_ne_zero k (h.eq_of_tgt _ _)
  · exact identityToSource_ne_zero k (h.eq_of_tgt _ _)

open CategoryTheory.Limits in
theorem standardArrowModule_exists_summand (M : ModuleCat.{u} (OneArrow k))
    (hM : ¬IsZero M) : ∃ i T, Nonempty (M ≅ standardArrowModule k i ⊞ T) := by
  obtain ⟨T, h | h | h⟩ := oneArrowModule_hasStandardSummand k M hM
  · exact ⟨2, T, h⟩
  · exact ⟨1, T, h⟩
  · exact ⟨0, T, h⟩

open scoped ModuleCat.Algebra in
/-- Each standard arrow module has only scalar endomorphisms. -/
theorem standardArrowModule_end_scalar (i : Fin 3) (g : End (standardArrowModule k i)) :
    ∃ a : k, g = algebraMap k (End (standardArrowModule k i)) a := by
  have he (f : k →ₗ[k] k) (x : k) : f x = f 1 * x := by
    simpa [smul_eq_mul, mul_comm] using f.map_smul x (1 : k)
  fin_cases i
  · obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
    refine ⟨t 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change k × PUnit.{u+1} at x
    change (t x.1, s x.2) = arrowAction _ (algebraMap k (OneArrow k) (t 1)) x
    rw [arrowAction_scalar]
    exact Prod.ext (he t x.1) (Subsingleton.elim _ _)
  · obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
    refine ⟨t 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change k × k at x
    change (t x.1, s x.2) = arrowAction _ (algebraMap k (OneArrow k) (t 1)) x
    rw [arrowAction_scalar]
    exact Prod.ext (he t x.1) ((h x.2).symm.trans (he t x.2))
  · obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
    refine ⟨s 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change PUnit.{u+1} × k at x
    change (t x.1, s x.2) = arrowAction _ (algebraMap k (OneArrow k) (s 1)) x
    rw [arrowAction_scalar]
    exact Prod.ext (Subsingleton.elim _ _) (he s x.2)

open scoped ModuleCat.Algebra in
/-- The endomorphism ring of each standard module is the coefficient field. -/
noncomputable def standardArrowModule_endRingEquiv (i : Fin 3) :
    k ≃+* End (standardArrowModule k i) := by
  letI : Nontrivial (End (standardArrowModule k i)) :=
    ⟨⟨1, 0, fun h => standardArrowModule_not_isZero k i
      ((Limits.IsZero.iff_id_eq_zero _).mpr h)⟩⟩
  exact RingEquiv.ofBijective (algebraMap k _) ⟨(algebraMap k _).injective,
    fun g => let ⟨a, ha⟩ := standardArrowModule_end_scalar k i g; ⟨a, ha.symm⟩⟩

theorem targetToSource_eq_zero (g : arrowTargetSimple k ⟶ arrowSourceSimple k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  exact (arrowModuleHom_eq_zero_iff s t h).mpr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem sourceToTarget_eq_zero (g : arrowSourceSimple k ⟶ arrowTargetSimple k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  exact (arrowModuleHom_eq_zero_iff s t h).mpr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem identityToTarget_eq_zero (g : arrowIdentity k ⟶ arrowTargetSimple k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  refine (arrowModuleHom_eq_zero_iff s t h).mpr ⟨Subsingleton.elim _ _, ?_⟩
  apply LinearMap.ext
  exact h

theorem sourceToIdentity_eq_zero (g : arrowSourceSimple k ⟶ arrowIdentity k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  refine (arrowModuleHom_eq_zero_iff s t h).mpr ⟨?_, Subsingleton.elim _ _⟩
  apply LinearMap.ext
  intro x
  have ht : t = 0 := Subsingleton.elim _ _
  simpa [ht] using (h x).symm

def arrowSimpleSequence : ShortComplex (ModuleCat (OneArrow k)) :=
  ShortComplex.mk (targetToIdentity k) (identityToSource k) (targetToSource_eq_zero k _)

theorem arrowSimpleSequence_shortExact : (arrowSimpleSequence k).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (arrowSimpleSequence k)).mpr
    intro x
    change (0, x.2) = (0, 0) ↔ ∃ z : k × PUnit.{u+1}, (z.1, 0) = x
    constructor
    · intro he
      exact ⟨(x.1, PUnit.unit), Prod.ext rfl (congrArg Prod.snd he).symm⟩
    · rintro ⟨z, rfl⟩
      rfl
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y he
    change (x.1, (0 : k)) = (y.1, 0) at he
    have hxy : (x.1 : k) = y.1 := congrArg (fun z : k × k => z.1) he
    exact Prod.ext hxy (Subsingleton.elim _ _)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    refine ⟨(0, x.2), ?_⟩
    change ((0 : PUnit.{u+1}), x.2) = x
    exact Prod.ext (Subsingleton.elim _ _) rfl

theorem arrowTargetSimple_projective : Projective (arrowTargetSimple k) :=
  arrowModule_projective_of_injective _ (fun _ _ _ => Subsingleton.elim _ _)

theorem arrowIdentity_projective : Projective (arrowIdentity k) :=
  arrowModule_projective_of_injective _ Function.injective_id

theorem targetToIdentity_factor (g : arrowTargetSimple k ⟶ arrowIdentity k) :
    ∃ h : arrowIdentity k ⟶ arrowIdentity k, targetToIdentity k ≫ h = g := by
  obtain ⟨s, t, hs, rfl⟩ := arrowModuleHom_exists g
  have hzero : s = 0 := Subsingleton.elim _ _
  subst s
  refine ⟨arrowModuleHom _ _ t t (by simp), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (t x.1, t 0) = (t x.1, 0)
  rw [map_zero]

open Abelian in
theorem arrowSimple_extClass_ne_zero :
    (arrowSimpleSequence_shortExact k).extClass ≠ 0 := by
  intro hz
  let S := arrowSimpleSequence k
  let hs := arrowSimpleSequence_shortExact k
  have he : hs.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) = 0 := by
    change (arrowSimpleSequence_shortExact k).extClass.comp _ _ = 0
    rw [hz, Ext.zero_comp]
  obtain ⟨e, heq⟩ := Ext.contravariant_sequence_exact₁ hs S.X₁
    (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) he
  let g := Ext.addEquiv₀ e
  have hg : g = 0 := identityToTarget_eq_zero k g
  have hE : e = 0 := by
    apply Ext.addEquiv₀.injective
    rw [map_zero]
    exact hg
  rw [hE, Ext.comp_zero] at heq
  have hid : 𝟙 S.X₁ = 0 := Ext.mk₀_bijective _ _ |>.1 (by simpa using heq.symm)
  apply targetToIdentity_ne_zero k
  change S.f = 0
  rw [← Category.id_comp S.f, hid]
  simp

open Abelian in
theorem arrowSource_ext_one_from_target
    (Y : ModuleCat.{u} (OneArrow k)) (x : Ext (arrowSourceSimple k) Y 1) :
    ∃ g : arrowTargetSimple k ⟶ Y,
      (arrowSimpleSequence_shortExact k).extClass.comp (Ext.mk₀ g) (add_zero 1) = x := by
  let S := arrowSimpleSequence k
  let hs : S.ShortExact := arrowSimpleSequence_shortExact k
  change ∃ g : S.X₁ ⟶ Y, hs.extClass.comp (Ext.mk₀ g) (add_zero 1) = x
  have : Projective S.X₂ := arrowIdentity_projective k
  have he : (Ext.mk₀ S.g).comp (show Ext S.X₃ Y 1 from x) (zero_add 1) = 0 :=
    Ext.eq_zero_of_projective _
  obtain ⟨e, heq⟩ := Ext.contravariant_sequence_exact₃ (S := S) hs Y
    (show Ext S.X₃ Y 1 from x) he (n₀ := 0) (add_zero 1)
  refine ⟨Ext.addEquiv₀ e, ?_⟩
  rw [Ext.mk₀_addEquiv₀_apply]
  exact heq

open Abelian in
theorem arrowSource_ext_one_self_zero (x : Ext (arrowSourceSimple k) (arrowSourceSimple k) 1) :
    x = 0 := by
  obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
  erw [targetToSource_eq_zero k g, Ext.mk₀_zero, Ext.comp_zero] at hg
  exact hg.symm

open Abelian in
theorem arrowSource_ext_one_identity_zero (x : Ext (arrowSourceSimple k) (arrowIdentity k) 1) :
    x = 0 := by
  obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
  obtain ⟨h, rfl⟩ := targetToIdentity_factor k g
  have he := (arrowSimpleSequence_shortExact k).extClass_comp
  change (arrowSimpleSequence_shortExact k).extClass.comp (Ext.mk₀ (targetToIdentity k)) _ = 0 at he
  erw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, he, Ext.zero_comp] at hg
  exact hg.symm

open Abelian in
/-- The extension from the source simple to the target simple is
parametrized by endomorphisms of the target simple. -/
noncomputable def arrowSource_target_ext_one_equiv :
    (arrowTargetSimple k ⟶ arrowTargetSimple k) ≃+
      Ext (arrowSourceSimple k) (arrowTargetSimple k) 1 := by
  let S := arrowSimpleSequence k
  let hs : S.ShortExact := arrowSimpleSequence_shortExact k
  let F : (S.X₁ ⟶ S.X₁) →+ Ext S.X₃ S.X₁ 1 :=
    (hs.extClass.precomp S.X₁ (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hF (g : S.X₁ ⟶ S.X₁) : F g = hs.extClass.comp (Ext.mk₀ g) (add_zero 1) := rfl
  change (S.X₁ ⟶ S.X₁) ≃+ Ext S.X₃ S.X₁ 1
  apply AddEquiv.ofBijective F
  constructor
  · intro g g' he
    have hz : F (g - g') = 0 := by rw [map_sub, he, sub_self]
    rw [hF] at hz
    obtain ⟨e, heq⟩ := Ext.contravariant_sequence_exact₁ hs S.X₁
      (Ext.mk₀ (g - g')) (add_zero 1) hz
    have hzero : (Ext.addEquiv₀ e : S.X₂ ⟶ S.X₁) = 0 :=
      identityToTarget_eq_zero k (Ext.addEquiv₀ e)
    have hE : e = 0 := by
      apply Ext.addEquiv₀.injective
      rw [map_zero]
      exact hzero
    rw [hE, Ext.comp_zero] at heq
    apply sub_eq_zero.mp
    apply (Ext.mk₀_bijective S.X₁ S.X₁).1
    rw [Ext.mk₀_zero]
    exact heq.symm
  · intro x
    obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
    exact ⟨g, (hF g).trans hg⟩

open scoped ModuleCat.Algebra in
/-- Each of the two successor Hom spaces in degree zero is generated
by the canonical nonzero arrow. -/
theorem targetToIdentity_is_scalar (g : arrowTargetSimple k ⟶ arrowIdentity k) :
    ∃ a : k, g = a • targetToIdentity k := by
  obtain ⟨h, rfl⟩ := targetToIdentity_factor k g
  obtain ⟨a, ha⟩ := standardArrowModule_end_scalar k 1 h
  refine ⟨a, ?_⟩
  change h = a • 𝟙 (arrowIdentity k) at ha
  rw [ha, Linear.comp_smul, Category.comp_id]

open scoped ModuleCat.Algebra in
theorem identityToSource_is_scalar (g : arrowIdentity k ⟶ arrowSourceSimple k) :
    ∃ a : k, g = a • identityToSource k := by
  obtain ⟨s, t, hs, rfl⟩ := arrowModuleHom_exists g
  refine ⟨s 1, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change k × k at x
  change (t x.1, s x.2) = arrowAction (0 : k →ₗ[k] PUnit.{u+1})
    (algebraMap k (OneArrow k) (s 1)) (0, x.2)
  rw [arrowAction_scalar]
  exact Prod.ext (Subsingleton.elim _ _) (by
    simpa [smul_eq_mul, mul_comm] using s.map_smul x.2 (1 : k))

open scoped ModuleCat.Algebra in
open Abelian in
theorem arrowSource_target_ext_one_is_scalar
    (x : Ext (arrowSourceSimple k) (arrowTargetSimple k) 1) :
    ∃ a : k, x = a • (arrowSimpleSequence_shortExact k).extClass := by
  obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
  obtain ⟨a, ha⟩ := standardArrowModule_end_scalar k 0 g
  change g = a • 𝟙 (arrowTargetSimple k) at ha
  refine ⟨a, hg.symm.trans ?_⟩
  rw [ha]
  let e : Ext (arrowSourceSimple k) (arrowTargetSimple k) 1 :=
    (arrowSimpleSequence_shortExact k).extClass
  exact (Ext.smul_eq_comp_mk₀ e a).symm

open Abelian in
theorem oneArrowExt_ge_two_eq_zero (M Y : ModuleCat.{u} (OneArrow k)) (n : ℕ)
    (x : Ext M Y (n + 2)) : x = 0 := by
  obtain ⟨P₀, P₁, i, p, hz, h₀, h₁, hs⟩ := oneArrowModule_projective_resolution M
  let S := ShortComplex.mk i p hz
  have hS : S.ShortExact := hs
  have : Projective S.X₂ := h₀
  have : Projective S.X₁ := h₁
  have he : (Ext.mk₀ S.g).comp x (zero_add (n + 2)) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS Y x he (n₀ := n + 1) (by omega)
  rw [Ext.eq_zero_of_projective y, Ext.comp_zero] at hy
  exact hy.symm

end StandardModules

end MO314570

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

end MO314570

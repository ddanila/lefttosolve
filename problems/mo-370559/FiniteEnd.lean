import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Fintype.Pigeonhole

open CategoryTheory

namespace MO370559

universe v u w z

variable {C : Type u} [Category.{v} C]

/-- Iteration of a natural endomorphism at a single object. -/
def iterate (t : 𝟭 C ⟶ 𝟭 C) (X : C) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => iterate t X n ≫ t.app X

theorem iterate_natural (t : 𝟭 C ⟶ 𝟭 C) {X Y : C} (f : X ⟶ Y)
    (n : ℕ) : iterate t X n ≫ f = f ≫ iterate t Y n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, Category.assoc]
    have ht : t.app X ≫ f = f ≫ t.app Y := (t.naturality f).symm
    rw [ht, ← Category.assoc, ih, Category.assoc]

/-- A natural operator with invertible differences of powers on the target
annihilates every map from an object with finitely many endomorphisms. -/
theorem eq_zero_of_finite_end [Preadditive C] (t : 𝟭 C ⟶ 𝟭 C)
    {X Y : C} [Finite (X ⟶ X)] (f : X ⟶ Y)
    (hY : ∀ m n : ℕ, m ≠ n → IsIso (iterate t Y m - iterate t Y n)) :
    f = 0 := by
  obtain ⟨m, n, hmn, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (iterate t X)
  have := hY m n hmn
  have h : f ≫ (iterate t Y m - iterate t Y n) = 0 := by
    rw [Preadditive.comp_sub, ← iterate_natural t f, ← iterate_natural t f, hpow, sub_self]
  apply (cancel_mono (iterate t Y m - iterate t Y n)).mp
  simpa only [Limits.zero_comp] using h

/-- An equivalence transports detection by objects with finite endomorphism sets. -/
theorem finite_end_detects_of_equivalence {D : Type w} [Category.{z} D]
    [Limits.HasZeroObject C] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroObject D] [Limits.HasZeroMorphisms D]
    (e : C ≌ D)
    (detect : ∀ Y : C, 𝟙 Y ≠ 0 → ∃ (X : C) (f : X ⟶ Y),
      Finite (X ⟶ X) ∧ f ≠ 0)
    (Y : D) (hY : 𝟙 Y ≠ 0) :
    ∃ (X : D) (f : X ⟶ Y), Finite (X ⟶ X) ∧ f ≠ 0 := by
  let i := e.counitIso.app Y
  have hn : 𝟙 (e.inverse.obj Y) ≠ 0 := by
    intro h
    apply hY
    have hm : 𝟙 ((e.inverse ⋙ e.functor).obj Y) = 0 := by
      change 𝟙 (e.functor.obj (e.inverse.obj Y)) = 0
      calc
        _ = e.functor.map (𝟙 (e.inverse.obj Y)) := (e.functor.map_id _).symm
        _ = 0 := by rw [h, Functor.map_zero]
    calc
      𝟙 Y = i.inv ≫ 𝟙 _ ≫ i.hom := by simp
      _ = 0 := by rw [hm, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨X, f, hfin, hf⟩ := detect _ hn
  refine ⟨e.functor.obj X, e.functor.map f ≫ i.hom,
    Finite.of_equiv _ e.fullyFaithfulFunctor.homEquiv, ?_⟩
  intro h
  apply hf
  apply e.functor.map_injective
  rw [Functor.map_zero]
  apply (cancel_mono i.hom).mp
  simpa only [Limits.zero_comp] using h

/-- A derived stalk of the regular module over a finite ring has finitely many endomorphisms. -/
theorem finite_end_regular_stalk (R : Type u) [Ring R] [Finite R]
    [HasDerivedCategory (ModuleCat.{u} R)] (n : ℤ) :
    Finite (End ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))) := by
  let M := ModuleCat.of R R
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} R) n
  have : Finite (M ⟶ M) := Finite.of_injective (fun f : End M => f.hom (1 : R)) (by
    intro f g h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    simpa only [smul_eq_mul, mul_one] using
      (f.hom.map_smul r (1 : R)).trans ((congrArg (r • ·) h).trans (g.hom.map_smul r 1).symm))
  exact Finite.of_equiv (M ⟶ M) ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv)

open CategoryTheory.Limits DerivedCategory HomologicalComplex
open scoped ZeroObject

private theorem regular_stalk_map {R : Type u} [Ring R]
    [HasDerivedCategory (ModuleCat.{u} R)] (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) (hn : ¬ IsZero (K.homology n)) :
    ∃ f : (singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶ Q.obj K, f ≠ 0 := by
  classical
  have hx : ∃ x : K.homology n, x ≠ 0 := by
    by_contra! h
    apply hn
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact h x
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance x
  let g : ModuleCat.of R R ⟶ K.cycles n :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)
  let S := (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) n).obj (ModuleCat.of R R)
  let f : S ⟶ K :=
    mkHomFromSingle (g ≫ K.iCycles n) (fun j _ => by rw [Category.assoc, iCycles_d, comp_zero])
  refine ⟨Q.map f, ?_⟩
  intro hf
  change Q.map f = 0 at hf
  have hh : homologyMap f n = 0 := by
    apply (cancel_epi ((homologyFunctorFactors (ModuleCat.{u} R) n).hom.app S)).mp
    change (homologyFunctorFactors (ModuleCat.{u} R) n).hom.app S ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).map f =
      (homologyFunctorFactors (ModuleCat.{u} R) n).hom.app S ≫
        (0 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).obj S ⟶
          (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).obj K)
    calc
      _ = (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map (Q.map f) ≫
          (homologyFunctorFactors (ModuleCat.{u} R) n).hom.app K :=
        (homologyFunctorFactors_hom_naturality f n).symm
      _ = _ := by rw [hf, Functor.map_zero, zero_comp, comp_zero]
  have hc : cyclesMap f n =
      S.iCycles n ≫ (singleObjXSelf (.up ℤ) n (ModuleCat.of R R)).hom ≫ g := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [cyclesMap_i, mkHomFromSingle_f]
    simp only [Category.assoc]
  have hz : cyclesMap f n ≫ K.homologyπ n = 0 := by
    rw [← homologyπ_naturality, hh, comp_zero]
  have hg : g ≫ K.homologyπ n = 0 := by
    let i := singleObjCyclesSelfIso (.up ℤ) n (ModuleCat.of R R)
    apply (cancel_epi i.hom).mp
    rw [comp_zero]
    have he : i.hom ≫ g = cyclesMap f n := by
      exact hc.symm
    rw [← Category.assoc, he, hz]
  apply hx
  have h := congrArg (fun h : ModuleCat.of R R ⟶ K.homology n => h (1 : R)) hg
  change (K.homologyπ n).hom ((LinearMap.toSpanSingleton R _ y) 1) = 0 at h
  have he : (LinearMap.toSpanSingleton R _ y) 1 = y := one_smul R y
  rw [he] at h
  exact hy.symm.trans h

/-- Over a finite ring the regular stalks detect nonzero objects of the derived category. -/
theorem finite_end_detects_derived (R : Type u) [Ring R] [Finite R]
    [HasDerivedCategory (ModuleCat.{u} R)] (Y : DerivedCategory (ModuleCat.{u} R))
    (hY : 𝟙 Y ≠ 0) : ∃ (X : DerivedCategory (ModuleCat.{u} R)) (f : X ⟶ Y),
      Finite (X ⟶ X) ∧ f ≠ 0 := by
  classical
  let K := Q.objPreimage Y
  let e := Q.objObjPreimageIso Y
  have hn : ∃ n : ℤ, ¬ IsZero (K.homology n) := by
    by_contra! h
    let f : K ⟶ 0 := 0
    have : QuasiIso f := (quasiIso_iff f).mpr (fun n =>
      (quasiIsoAt_iff_isIso_homologyMap f n).mpr
        (IsZero.isIso (h n) ((HomologicalComplex.homologyFunctor _ _ n).map_isZero (isZero_zero _)) _))
    let i := e.symm ≪≫ asIso (Q.map f) ≪≫ Q.mapZeroObject
    exact hY (((isZero_zero _).of_iso i).eq_zero_of_src _)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨f, hf⟩ := regular_stalk_map K n hn
  refine ⟨_, f ≫ e.hom, finite_end_regular_stalk R n, ?_⟩
  intro h
  apply hf
  apply (cancel_mono e.hom).mp
  simpa only [zero_comp] using h

section LiftOperator

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]

private def complexOperator (t : 𝟭 A ⟶ 𝟭 A) :
    𝟭 (CochainComplex A ℤ) ⟶ 𝟭 (CochainComplex A ℤ) where
  app K :=
    { f := fun n => t.app (K.X n)
      comm' := fun i j _ => (t.naturality (K.d i j)).symm }
  naturality K L f := by
    ext n
    exact t.naturality (f.f n)

/-- An operator on modules induces a natural operator after localization. -/
noncomputable def derivedOperator (t : 𝟭 A ⟶ 𝟭 A) :
    𝟭 (DerivedCategory A) ⟶ 𝟭 (DerivedCategory A) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (.up ℤ))
    Q Q (𝟭 _) (𝟭 _) ((Functor.leftUnitor Q).inv ≫
      Functor.whiskerRight (complexOperator t) Q ≫ (Functor.leftUnitor Q).hom)

private theorem derivedOperator_app_Q (t : 𝟭 A ⟶ 𝟭 A) (K : CochainComplex A ℤ) :
    (derivedOperator t).app (Q.obj K) = Q.map ((complexOperator t).app K) := by
  simp [derivedOperator]

theorem derivedOperator_app_stalk (t : 𝟭 A ⟶ 𝟭 A) (M : A) (n : ℤ) :
    (derivedOperator t).app ((singleFunctor A n).obj M) =
      (singleFunctor A n).map (t.app M) := by
  let F := HomologicalComplex.single A (.up ℤ) n
  change (derivedOperator t).app (Q.obj (F.obj M)) = Q.map (F.map (t.app M))
  rw [derivedOperator_app_Q]
  congr 1
  ext i
  by_cases hi : i = n
  · subst i
    change t.app ((F.obj M).X n) = (F.map (t.app M)).f n
    rw [single_map_f_self]
    have h := t.naturality (singleObjXSelf (.up ℤ) n M).hom
    change (singleObjXSelf (.up ℤ) n M).hom ≫ t.app M =
      t.app ((F.obj M).X n) ≫ (singleObjXSelf (.up ℤ) n M).hom at h
    simp only [Functor.id_obj]
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact (isZero_single_obj_X (.up ℤ) n M i hi).eq_of_src _ _

theorem no_equivalence_of_operator {R : Type w} [Ring R] [Finite R]
    [HasDerivedCategory (ModuleCat.{w} R)] (t : 𝟭 A ⟶ 𝟭 A) (M : A)
    (hM : 𝟙 M ≠ 0) (n : ℤ)
    (hpow : ∀ i j : ℕ, i ≠ j → IsIso (iterate t M i - iterate t M j)) :
    ¬ Nonempty (DerivedCategory (ModuleCat.{w} R) ≌ DerivedCategory A) := by
  rintro ⟨e⟩
  let F := singleFunctor A n
  have hn : 𝟙 (F.obj M) ≠ 0 := by
    intro h
    apply hM
    apply F.map_injective
    exact (F.map_id M).trans (h.trans (F.map_zero _ _).symm)
  obtain ⟨X, f, hfin, hf⟩ := finite_end_detects_of_equivalence e
    (finite_end_detects_derived R) (F.obj M) hn
  have hmap (i : ℕ) : iterate (derivedOperator t) (F.obj M) i = F.map (iterate t M i) := by
    induction i with
    | zero => simp [iterate]
    | succ i ih =>
      rw [iterate, iterate, ih, derivedOperator_app_stalk, Functor.map_comp]
  apply hf
  apply eq_zero_of_finite_end (derivedOperator t) f
  intro i j hij
  rw [hmap, hmap, ← Functor.map_sub]
  have := hpow i j hij
  infer_instance

end LiftOperator

section CentralElement

variable {R : Type u} [Ring R]

/-- Multiplication by a central element acts naturally on left modules. -/
def centralOperator (r : R) (hr : ∀ a : R, r * a = a * r) :
    𝟭 (ModuleCat.{u} R) ⟶ 𝟭 (ModuleCat.{u} R) where
  app M := ModuleCat.ofHom
    { toFun := fun x => r • x
      map_add' := smul_add r
      map_smul' := fun a x => by
        change r • (a • x) = a • (r • x)
        rw [← mul_smul, hr, mul_smul] }
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (f.hom.map_smul r x).symm

/-- A central element with distinct powers under a map to a field excludes a
derived equivalence with the module category of a finite ring. -/
theorem no_equivalence_of_field_image {B : Type w} [Ring B] [Finite B]
    [HasDerivedCategory (ModuleCat.{w} B)] [HasDerivedCategory (ModuleCat.{u} R)]
    {K : Type u} [Field K] (φ : R →+* K) (r : R)
    (hr : ∀ a : R, r * a = a * r)
    (hpow : Function.Injective fun n : ℕ => φ r ^ n) :
    ¬ Nonempty (DerivedCategory (ModuleCat.{w} B) ≌ DerivedCategory (ModuleCat.{u} R)) := by
  let _ : Module R K := Module.compHom K φ
  let M := ModuleCat.of R K
  let t := centralOperator r hr
  have hn : 𝟙 M ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun f : M ⟶ M => f.hom (1 : K)) h)
  apply no_equivalence_of_operator t M hn 0
  intro i j hij
  have eval (n : ℕ) (x : K) : (iterate t M n).hom x = φ r ^ n * x := by
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      change φ r * (iterate t M n).hom x = _
      rw [ih, pow_succ', mul_assoc]
  let d := φ r ^ i - φ r ^ j
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hij (hpow h))
  have hs : Function.Bijective (iterate t M i - iterate t M j).hom := by
    have he (x : K) : (iterate t M i - iterate t M j).hom x = d * x := by
      change (iterate t M i).hom x - (iterate t M j).hom x = _
      rw [eval, eval, sub_mul]
    constructor
    · intro x y h
      rw [he, he] at h
      exact mul_left_cancel₀ hd h
    · intro x
      refine ⟨d⁻¹ * x, ?_⟩
      rw [he, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  let e := LinearEquiv.ofBijective _ hs
  exact ⟨⟨ModuleCat.ofHom e.symm.toLinearMap, by
    constructor <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
    · exact e.symm_apply_apply x
    · exact e.apply_symm_apply x⟩⟩

/-- The fraction-field image of the polynomial indeterminate has distinct powers. -/
theorem fraction_X_powers_injective (k : Type u) [Field k] :
    Function.Injective fun n : ℕ =>
      (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) ^ n := by
  intro i j h
  have he : (Polynomial.X : Polynomial k) ^ i = Polynomial.X ^ j :=
    (IsFractionRing.injective (Polynomial k) (RatFunc k)) (by simpa only [map_pow] using h)
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree he

end CentralElement

end MO370559

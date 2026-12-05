import «problems».«mo-314570».Arrow
import «problems».«mo-314570».DerivedSplit

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u

/-- Each indecomposable in the unbounded derived category of the
one-arrow algebra is a stalk of one of the three standard modules. -/
theorem oneArrowDerivedIndecomposable_isStalk (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (X : DerivedCategory (ModuleCat.{u} (OneArrow k))) (hX : Indecomposable X) :
    ∃ (n : ℤ) (i : Fin 3), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{u} (OneArrow k)) (ComplexShape.up ℤ) n).obj
        (standardArrowModule k i))) :=
  derivedIndecomposable_isStalk oneArrowModule_projective_resolution
    (standardArrowModule k) (standardArrowModule_not_isZero k)
    (standardArrowModule_exists_summand k) X hX

/-- A field endomorphism ring forces an object to be indecomposable. -/
theorem indecomposable_of_fieldEnd {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {k : Type*} [Field k] {X : C} (r : k ≃+* End X) :
    Indecomposable X := by
  refine ⟨?_, ?_⟩
  · intro h
    apply one_ne_zero (α := k)
    apply r.injective
    rw [map_one, map_zero]
    exact (IsZero.iff_id_eq_zero _).mp h
  · intro A B e
    let p : End X := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    have hp : p * p = p := by
      change p ≫ p = p
      simp [p]
    have hq : r.symm p * r.symm p = r.symm p := by rw [← map_mul, hp]
    rcases eq_zero_or_one_of_sq_eq_self (by simpa only [pow_two] using hq) with h | h
    · have hp₀ : p = 0 := by
        simpa using congrArg r h
      left
      apply (IsZero.iff_id_eq_zero _).mpr
      have h := congrArg (fun t : End X => biprod.inl ≫ e.inv ≫ t ≫ e.hom ≫ biprod.fst) hp₀
      simpa [p] using h
    · have hp₁ : p = 1 := by
        simpa using congrArg r h
      right
      apply (IsZero.iff_id_eq_zero _).mpr
      have h := congrArg (fun t : End X => biprod.inr ≫ e.inv ≫ t ≫ e.hom ≫ biprod.snd) hp₁
      simpa [p, End.one_def] using h.symm

/-- The stalk embedding preserves the scalar endomorphism ring. -/
noncomputable def standardArrowStalk_endRingEquiv (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (n : ℤ) (i : Fin 3) :
    k ≃+* End ((DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
      (standardArrowModule k i)) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n
  let e := (Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd (standardArrowModule k i)
  let r : End (standardArrowModule k i) ≃+* End (F.obj (standardArrowModule k i)) :=
    { e with map_add' := fun x y => F.map_add (f := x) (g := y) }
  exact (standardArrowModule_endRingEquiv k i).trans r

theorem standardArrowStalk_indecomposable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (n : ℤ) (i : Fin 3) :
    Indecomposable ((DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
      (standardArrowModule k i)) :=
  indecomposable_of_fieldEnd (standardArrowStalk_endRingEquiv k n i)

/-- The three standard modules represent distinct isomorphism classes. -/
theorem standardArrowModule_eq_of_iso (k : Type u) [Field k] (i j : Fin 3)
    (e : standardArrowModule k i ≅ standardArrowModule k j) : i = j := by
  have hn (a b : Fin 3) (f : standardArrowModule k a ≅ standardArrowModule k b)
      (hf : f.hom = 0) : False := by
    apply standardArrowModule_not_isZero k a
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← f.hom_inv_id, hf, zero_comp]
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hn _ _ e.symm (identityToTarget_eq_zero k e.inv)).elim
  · exact (hn _ _ e (targetToSource_eq_zero k e.hom)).elim
  · exact (hn _ _ e (identityToTarget_eq_zero k e.hom)).elim
  · rfl
  · exact (hn _ _ e.symm (sourceToIdentity_eq_zero k e.inv)).elim
  · exact (hn _ _ e (sourceToTarget_eq_zero k e.hom)).elim
  · exact (hn _ _ e (sourceToIdentity_eq_zero k e.hom)).elim
  · rfl

/-- Two standard stalks are isomorphic only if both labels agree. -/
theorem standardArrowStalk_eq_of_iso (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (n m : ℤ) (i j : Fin 3)
    (e : (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
        (standardArrowModule k i) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) m).obj
        (standardArrowModule k j)) :
    n = m ∧ i = j := by
  let C := ModuleCat.{u} (OneArrow k)
  let c := ComplexShape.up ℤ
  let A := (HomologicalComplex.single C c n).obj (standardArrowModule k i)
  let B := (HomologicalComplex.single C c m).obj (standardArrowModule k j)
  let H := DerivedCategory.homologyFunctor C n
  let d : A.homology n ≅ B.homology n :=
    ((DerivedCategory.homologyFunctorFactors C n).app A).symm ≪≫ H.mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors C n).app B
  let a := HomologicalComplex.singleObjHomologySelfIso c n (standardArrowModule k i)
  have h : n = m := by
    by_contra hn
    have hz : IsZero (B.homology n) :=
      (HomologicalComplex.exactAt_single_obj c m (standardArrowModule k j) n hn).isZero_homology
    exact standardArrowModule_not_isZero k i (hz.of_iso (a.symm ≪≫ d))
  subst m
  exact ⟨rfl, standardArrowModule_eq_of_iso k i j
    (a.symm ≪≫ d ≪≫ HomologicalComplex.singleObjHomologySelfIso c n (standardArrowModule k j))⟩

/-- Indecomposables are parametrized by their stalk degree and one of
the three standard module labels. -/
theorem oneArrowDerived_indecomposable_iff (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (X : DerivedCategory (ModuleCat.{u} (OneArrow k))) :
    Indecomposable X ↔ ∃! a : ℤ × Fin 3, Nonempty
      (X ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) a.1).obj
        (standardArrowModule k a.2)) := by
  constructor
  · intro h
    obtain ⟨n, i, ⟨e⟩⟩ := oneArrowDerivedIndecomposable_isStalk k X h
    refine ⟨(n, i), ⟨e⟩, ?_⟩
    rintro ⟨m, j⟩ ⟨f⟩
    obtain ⟨hm, hj⟩ := standardArrowStalk_eq_of_iso k m n j i (f.symm ≪≫ e)
    exact Prod.ext hm hj
  · rintro ⟨⟨n, i⟩, ⟨e⟩, _⟩
    have h := standardArrowStalk_indecomposable k n i
    exact ⟨fun hz => h.1 (hz.of_iso e.symm), fun A B d => h.2 A B (e.symm ≪≫ d)⟩

section StalkMorphisms

open Abelian

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- Positive Ext degree is the source stalk degree minus the target
stalk degree in cohomological indexing. -/
noncomputable def stalkHomAddEquivExt [HasExt C] (X Y : C) (n m : ℤ)
    (d : ℕ) (hd : (d : ℤ) = n - m) :
    ((DerivedCategory.singleFunctor C n).obj X ⟶ (DerivedCategory.singleFunctor C m).obj Y)
      ≃+ Ext X Y d := by
  let F := shiftFunctor (DerivedCategory C) n
  let s := DerivedCategory.singleFunctors C
  let eX := (s.shiftIso n 0 n (by omega)).app X
  let eY := (s.shiftIso n (m - n) m (by omega)).app Y ≪≫
      ((s.shiftIso (d : ℤ) (m - n) 0 (by omega)).app Y).symm
  let eF : ((s.functor n).obj X ⟶ (s.functor m).obj Y) ≃+
      (F.obj ((s.functor n).obj X) ⟶ F.obj ((s.functor m).obj Y)) :=
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
      map_add' := fun x y => F.map_add (f := x) (g := y) }
  let eXY : (F.obj ((s.functor n).obj X) ⟶ F.obj ((s.functor m).obj Y)) ≃+
      ShiftedHom ((s.functor 0).obj X) ((s.functor 0).obj Y) (d : ℤ) :=
    { toEquiv := eX.homCongr eY
      map_add' := fun x y => by simp [Iso.homCongr, Preadditive.comp_add, Preadditive.add_comp] }
  exact eF.trans (eXY.trans Ext.homAddEquiv.symm)

/-- The stalk comparison also respects linear structure. -/
noncomputable def stalkHomLinearEquivExt (R : Type*) [Ring R] [Linear R C]
    [HasExt C] (X Y : C) (n m : ℤ) (d : ℕ) (hd : (d : ℤ) = n - m) :
    ((DerivedCategory.singleFunctor C n).obj X ⟶ (DerivedCategory.singleFunctor C m).obj Y)
      ≃ₗ[R] Ext X Y d where
  toAddEquiv := stalkHomAddEquivExt X Y n m d hd
  map_smul' a f := by
    let F := shiftFunctor (DerivedCategory C) n
    let s := DerivedCategory.singleFunctors C
    let eX := (s.shiftIso n 0 n (by omega)).app X
    let eY := (s.shiftIso n (m - n) m (by omega)).app Y ≪≫
      ((s.shiftIso (d : ℤ) (m - n) 0 (by omega)).app Y).symm
    let E := (Ext.homLinearEquiv (R := R) (X := X) (Y := Y) (n := d)).symm
    change E (eX.inv ≫ F.map (a • f) ≫ eY.hom) = a • E (eX.inv ≫ F.map f ≫ eY.hom)
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, map_smul]

/-- There are no negative Ext-degree maps between stalks. -/
theorem stalkHom_eq_zero_of_lt (X Y : C) {n m : ℤ} (h : n < m)
    (f : (DerivedCategory.singleFunctor C n).obj X ⟶ (DerivedCategory.singleFunctor C m).obj Y) :
    f = 0 :=
  (DerivedCategory.TStructure.t (C := C)).zero_of_isLE_of_isGE f n m h
    inferInstance inferInstance

end StalkMorphisms

section OneArrowGraph

open Abelian

variable (k : Type u) [Field k]

private theorem exists_ne_zero_iff_of_addEquiv {A B : Type*} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) : (∃ x : A, x ≠ 0) ↔ ∃ y : B, y ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, fun h => hx (e.injective (h.trans e.map_zero.symm))⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, fun h => hy (e.symm.injective (h.trans e.symm.map_zero.symm))⟩

theorem standardArrowHom_nonzero_iff (i j : Fin 3) :
    (∃ f : standardArrowModule k i ⟶ standardArrowModule k j, f ≠ 0) ↔
      i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by
  by_cases h : i = j
  · subst j
    have hn : (𝟙 (standardArrowModule k i)) ≠ 0 := fun h =>
      standardArrowModule_not_isZero k i ((IsZero.iff_id_eq_zero _).mpr h)
    simp [show ∃ f : standardArrowModule k i ⟶ _, f ≠ 0 from ⟨_, hn⟩]
  · fin_cases i <;> fin_cases j <;> simp at h
    all_goals
      conv_rhs => simp
      simp only [iff_true, iff_false]
    · exact ⟨_, targetToIdentity_ne_zero k⟩
    · rintro ⟨f, hf⟩
      exact hf (targetToSource_eq_zero k f)
    · rintro ⟨f, hf⟩
      exact hf (identityToTarget_eq_zero k f)
    · exact ⟨_, identityToSource_ne_zero k⟩
    · rintro ⟨f, hf⟩
      exact hf (sourceToTarget_eq_zero k f)
    · rintro ⟨f, hf⟩
      exact hf (sourceToIdentity_eq_zero k f)

theorem standardArrowExt_one_nonzero_iff (i j : Fin 3) :
    (∃ f : Ext (standardArrowModule k i) (standardArrowModule k j) 1, f ≠ 0) ↔
      i = 2 ∧ j = 0 := by
  fin_cases i
  · let := arrowTargetSimple_projective k
    fin_cases j <;> (conv_rhs => simp) <;> rw [iff_false] <;> rintro ⟨f, hf⟩ <;>
      exact hf (Ext.eq_zero_of_projective (P := arrowTargetSimple k) f)
  · let := arrowIdentity_projective k
    fin_cases j <;> (conv_rhs => simp) <;> rw [iff_false] <;> rintro ⟨f, hf⟩ <;>
      exact hf (Ext.eq_zero_of_projective (P := arrowIdentity k) f)
  · fin_cases j <;> (conv_rhs => simp) <;> simp only [iff_true, iff_false]
    · exact ⟨_, arrowSimple_extClass_ne_zero k⟩
    · rintro ⟨f, hf⟩
      exact hf (arrowSource_ext_one_identity_zero k f)
    · rintro ⟨f, hf⟩
      exact hf (arrowSource_ext_one_self_zero k f)

/-- The order on the directed line, expressed in cohomological degrees. -/
noncomputable def standardArrowLineIndex : ℤ × Fin 3 ≃ ℤ :=
  Equiv.ofBijective (fun a : ℤ × Fin 3 => -3 * a.1 + (a.2.val : ℤ)) (by
    constructor
    · rintro ⟨n, i⟩ ⟨m, j⟩ h
      change -3 * n + (i.val : ℤ) = -3 * m + (j.val : ℤ) at h
      have hnm : n = m := by omega
      have hij : i.val = j.val := by omega
      exact Prod.ext hnm (Fin.ext hij)
    · intro r
      let i : Fin 3 := ⟨(r % 3).toNat, by omega⟩
      refine ⟨(-(r / 3), i), ?_⟩
      change -3 * -(r / 3) + ((r % 3).toNat : ℤ) = r
      omega)

/-- The nonzero morphisms between the standard stalks give an oriented
integer line, with the three labels in each cohomological degree consecutive. -/
theorem standardArrowStalk_nonzeroHom_iff [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (n m : ℤ) (i j : Fin 3) :
    (∃ f : (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
        (standardArrowModule k i) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) m).obj
        (standardArrowModule k j), f ≠ 0) ↔
      -3 * m + (j.val : ℤ) = -3 * n + (i.val : ℤ) ∨
      -3 * m + (j.val : ℤ) = -3 * n + (i.val : ℤ) + 1 := by
  let X := standardArrowModule k i
  let Y := standardArrowModule k j
  rcases lt_trichotomy n m with h | h | h
  · have hz : ¬∃ f : (DerivedCategory.singleFunctor _ n).obj X ⟶
          (DerivedCategory.singleFunctor _ m).obj Y, f ≠ 0 := by
      rintro ⟨f, hf⟩
      exact hf (stalkHom_eq_zero_of_lt X Y h f)
    change (∃ f : (DerivedCategory.singleFunctor _ n).obj X ⟶
      (DerivedCategory.singleFunctor _ m).obj Y, f ≠ 0) ↔ _
    simp only [iff_false_intro hz, false_iff]
    omega
  · subst m
    rw [exists_ne_zero_iff_of_addEquiv (stalkHomAddEquivExt X Y n n 0 (by omega)),
        exists_ne_zero_iff_of_addEquiv Ext.addEquiv₀]
    rw [standardArrowHom_nonzero_iff]
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · by_cases h₁ : n - m = 1
    · rw [exists_ne_zero_iff_of_addEquiv (stalkHomAddEquivExt X Y n m 1 (by omega))]
      rw [standardArrowExt_one_nonzero_iff]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · have h₂ : (((n - m - 2).toNat + 2 : ℕ) : ℤ) = n - m := by omega
      rw [exists_ne_zero_iff_of_addEquiv
        (stalkHomAddEquivExt X Y n m ((n - m - 2).toNat + 2) h₂)]
      have hz : ¬∃ f : Ext X Y ((n - m - 2).toNat + 2), f ≠ 0 := by
        rintro ⟨f, hf⟩
        exact hf (oneArrowExt_ge_two_eq_zero k X Y _ f)
      simp only [iff_false_intro hz, false_iff]
      omega

private theorem cyclic_of_linearEquiv {R : Type*} [Ring R] {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (g : B) (hg : ∀ f : B, ∃ c : R, f = c • g) :
    ∃ g : A, ∀ f : A, ∃ c : R, f = c • g := by
  refine ⟨e.symm g, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg (e f)
  exact ⟨c, e.injective (by rw [hc, map_smul, e.apply_symm_apply])⟩

open scoped ModuleCat.Algebra in
/-- Each successor Hom space in the one-block line is generated by
one element over the coefficient field. -/
theorem standardArrowStalk_successor_cyclic [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (n m : ℤ) (i j : Fin 3)
    (h : -3 * m + (j.val : ℤ) = -3 * n + (i.val : ℤ) + 1) :
    ∃ (g : (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
        (standardArrowModule k i) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) m).obj
        (standardArrowModule k j)), ∀ f, ∃ a : k, f = a • g := by
  let X := standardArrowModule k i
  let Y := standardArrowModule k j
  change ∃ (g : (DerivedCategory.singleFunctor _ n).obj X ⟶
      (DerivedCategory.singleFunctor _ m).obj Y), ∀ f, ∃ a : k, f = a • g
  by_cases hn : m = n
  · have hi : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    let e := (stalkHomLinearEquivExt k X Y n m 0 (by omega)).trans (Ext.linearEquiv₀ (R := k))
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cyclic_of_linearEquiv e (targetToIdentity k) (targetToIdentity_is_scalar k)
    · exact cyclic_of_linearEquiv e (identityToSource k) (identityToSource_is_scalar k)
  · have hi : i = 2 ∧ j = 0 := by
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    have hm : n - m = 1 := by omega
    let e := stalkHomLinearEquivExt k X Y n m 1 (by omega)
    rcases hi with ⟨rfl, rfl⟩
    exact cyclic_of_linearEquiv e _ (arrowSource_target_ext_one_is_scalar k)

end OneArrowGraph

end MO314570

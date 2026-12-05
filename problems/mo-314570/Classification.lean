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

end MO314570

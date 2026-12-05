import «problems».«mo-314570».TwoBlocks
import «problems».«mo-314570».Line

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v w

private theorem nonzeroHom_congr {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {A B A' B' : C} (s : A ≅ A') (t : B ≅ B') :
    (∃ f : A ⟶ B, f ≠ 0) ↔ ∃ f : A' ⟶ B', f ≠ 0 := by
  have h {X Y X' Y' : C} (e : X ≅ X') (d : Y ≅ Y')
      (f : X ⟶ Y) (hf : f ≠ 0) : e.inv ≫ f ≫ d.hom ≠ 0 := by
    intro hz
    apply hf
    apply (cancel_mono d.hom).mp
    rw [zero_comp]
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    exact hz
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, h s t f hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, h s.symm t.symm f hf⟩

section Witness

variable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]

local notation "Dₐ" => DerivedCategory (ModuleCat (OneArrow k × OneArrow k))

/-- Every ordinary autoequivalence of the witness permutes the two blocks
and acts on each block by a translation of the line. -/
theorem witnessAutoequivalence_translates (E : Dₐ ≌ Dₐ) :
    ∃ (π : Equiv.Perm Bool) (t : Bool → ℤ), ∀ b z,
      Nonempty (E.functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k (π b) (z + t b)) := by
  classical
  have h (a : Bool × ℤ) := (witnessIndecomposable_iff k
    (E.functor.obj (witnessLineObject k a.1 a.2))).mp
      (equivalence_preservesIndecomposable E _ (witnessLineObject_indecomposable k a.1 a.2))
  choose F hF using fun a => (h a).exists
  have hi : Function.Injective F := by
    intro a b hab
    obtain ⟨ea⟩ := hF a
    obtain ⟨eb⟩ := hF b
    rw [← hab] at eb
    let e := E.functor.preimageIso (ea ≪≫ eb.symm)
    have h' := (witnessIndecomposable_iff k (witnessLineObject k a.1 a.2)).mp
      (witnessLineObject_indecomposable k a.1 a.2)
    exact h'.unique (show Nonempty (witnessLineObject k a.1 a.2 ≅ witnessLineObject k a.1 a.2)
      from ⟨Iso.refl _⟩) ⟨e⟩
  have hmap (a b : Bool × ℤ) (hab : TwoLineHom a b) : TwoLineHom (F a) (F b) := by
    obtain ⟨f, hf⟩ := (witnessLineObject_nonzeroHom_iff k a.1 b.1 a.2 b.2).mpr hab
    obtain ⟨ea⟩ := hF a
    obtain ⟨eb⟩ := hF b
    apply (witnessLineObject_nonzeroHom_iff k (F a).1 (F b).1 (F a).2 (F b).2).mp
    exact (nonzeroHom_congr ea eb).mp ⟨E.functor.map f, fun hz => hf (E.functor.zero_of_map_zero f hz)⟩
  obtain ⟨π, t, ht⟩ := twoLineHom_preserving_translation F hi hmap
  exact ⟨π, t, fun b z => by simpa only [ht b z] using hF (b, z)⟩

/-- Transport the unit shift through an ordinary category equivalence. -/
noncomputable def transportedShift {C : Type w} [Category C] [HasShift C ℤ] (E : C ≌ Dₐ) : Dₐ ≌ Dₐ :=
  E.symm.trans ((shiftEquiv' C 1 (-1) (by omega)).trans E)

theorem transportedShift_translates {C : Type w} [Category C] [HasShift C ℤ] (E : C ≌ Dₐ) :
    ∃ (π : Equiv.Perm Bool) (t : Bool → ℤ), ∀ b z,
      Nonempty ((transportedShift k E).functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k (π b) (z + t b)) :=
  witnessAutoequivalence_translates k (transportedShift k E)

omit [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))] in
/-- Every nonzero object in either block has a retract on its directed line. -/
theorem oneBlock_exists_line_retract (X : ArrowDerived k) (hX : ¬IsZero X) :
    ∃ z, Nonempty (Retract (arrowLineObject k z) X) := by
  obtain ⟨n, i, T, ⟨e⟩⟩ := derived_exists_stalk_summand oneArrowModule_projective_resolution
    (standardArrowModule k) (standardArrowModule_exists_summand k) X hX
  let z := standardArrowLineIndex (n, i)
  have hz : standardArrowLineIndex.symm z = (n, i) := standardArrowLineIndex.symm_apply_apply _
  have e' : X ≅ arrowLineObject k z ⊞ T := by
    simpa only [arrowLineObject, hz, DerivedCategory.Q_obj_single_obj] using e
  exact ⟨z, ⟨{ i := biprod.inl ≫ e'.inv, r := e'.hom ≫ biprod.fst, retract := by simp }⟩⟩

/-- Every nonzero witness object contains a standard line object as a retract. -/
theorem witness_exists_line_retract (X : Dₐ) (hX : ¬IsZero X) :
    ∃ b z, Nonempty (Retract (witnessLineObject k b z) X) := by
  classical
  let E := productModuleDerivedEquivalence (OneArrow k)
  let A := (E.inverse.obj X).1
  let B := (E.inverse.obj X).2
  have hn : ¬IsZero A ∨ ¬IsZero B := by
    by_contra! h
    have hz : IsZero (E.inverse.obj X) := (productIsZero_iff _).mpr h
    exact hX ((E.functor.map_isZero hz).of_iso (E.counitIso.app X).symm)
  have liftRetract (b : Bool) (z : ℤ)
      (r : Retract (twoLineObject k b z) (E.inverse.obj X)) :
      Retract (witnessLineObject k b z) X :=
    { i := E.functor.map r.i ≫ (E.counitIso.app X).hom
      r := (E.counitIso.app X).inv ≫ E.functor.map r.r
      retract := by
        change (E.functor.map r.i ≫ (E.counitIso.app X).hom) ≫
          ((E.counitIso.app X).inv ≫ E.functor.map r.r) =
            𝟙 (E.functor.obj (twoLineObject k b z))
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← E.functor.map_comp, r.retract, E.functor.map_id] }
  rcases hn with h | h
  · obtain ⟨z, ⟨r⟩⟩ := oneBlock_exists_line_retract k A h
    refine ⟨false, z, ⟨liftRetract false z { i := (r.i, 0), r := (r.r, 0), retract := ?_ }⟩⟩
    apply Prod.ext
    · exact r.retract
    · exact (isZero_zero (ArrowDerived k)).eq_of_src _ _
  · obtain ⟨z, ⟨r⟩⟩ := oneBlock_exists_line_retract k B h
    refine ⟨true, z, ⟨liftRetract true z { i := (0, r.i), r := (0, r.r), retract := ?_ }⟩⟩
    apply Prod.ext
    · exact (isZero_zero (ArrowDerived k)).eq_of_src _ _
    · exact r.retract

/-- Once triangle exactness confines the Hom support to two positions,
a standard retract forces the two positions to be consecutive on one line. -/
theorem witness_shift_positions_of_cone_support (X : Dₐ) (hX : ¬IsZero X)
    (b : Bool) (n : ℤ) (a : Bool × ℤ)
    (hs : ∀ c j, (∃ f : witnessLineObject k c j ⟶ X, f ≠ 0) →
      (c, j) = (b, n + 1) ∨ (c, j) = (a.1, a.2 - 1)) :
    a.1 = b ∧ (a.2 = n + 1 ∨ a.2 = n + 3) := by
  obtain ⟨c, j, ⟨r⟩⟩ := witness_exists_line_retract k X hX
  have H (s : ℤ) (h : LineHom s j) : ∃ f : witnessLineObject k c s ⟶ X, f ≠ 0 := by
    obtain ⟨f, hf⟩ := (witnessLineObject_nonzeroHom_iff k c c s j).mpr ⟨rfl, h⟩
    refine ⟨f ≫ r.i, fun hz => hf ?_⟩
    have h' := congrArg (fun g => g ≫ r.r) hz
    simpa [Category.assoc, r.retract] using h'
  exact shift_positions_of_cone_support b c n j a
    (hs c (j - 1) (H (j - 1) (Or.inr (by omega))))
    (hs c j (H j (Or.inl rfl)))

/-- The Hom exact sequence confines the cone to two possible standard
sources. The successor factorization deals with the cokernel term,
and invertibility of nonzero endomorphisms deals with the kernel term. -/
theorem witness_cone_support_of_exact (b : Bool) (n : ℤ) (a : Bool × ℤ) (Z : Dₐ)
    (f : witnessLineObject k b n ⟶ witnessLineObject k b (n + 1))
    (g : witnessLineObject k b (n + 1) ⟶ Z)
    (h : Z ⟶ witnessLineObject k a.1 a.2)
    (s : witnessLineObject k a.1 a.2 ⟶ witnessLineObject k a.1 (a.2 + 1))
    (hf : f ≠ 0) (hs : s ≠ 0) (hfg : f ≫ g = 0) (hhs : h ≫ s = 0)
    (hex : ∀ c j (x : witnessLineObject k c j ⟶ Z), x ≫ h = 0 →
      ∃ y : witnessLineObject k c j ⟶ witnessLineObject k b (n + 1), y ≫ g = x)
    (c : Bool) (j : ℤ) (x : witnessLineObject k c j ⟶ Z) (hx : x ≠ 0) :
    (c, j) = (b, n + 1) ∨ (c, j) = (a.1, a.2 - 1) := by
  classical
  by_cases hxh : x ≫ h = 0
  · obtain ⟨y, hy⟩ := hex c j x hxh
    have hy₀ : y ≠ 0 := by
      intro hz
      exact hx (hy.symm.trans (by rw [hz, zero_comp]))
    obtain ⟨hc, hj | hj⟩ := (witnessLineObject_nonzeroHom_iff k c b j (n + 1)).mp ⟨y, hy₀⟩
    · exact Or.inl (Prod.ext hc hj.symm)
    · have hnj : j = n := by omega
      subst c
      subst j
      obtain ⟨e, he⟩ := witnessLineObject_successor_factor k b n f hf y
      exact (hx (by rw [← hy, ← he, Category.assoc, hfg, Limits.comp_zero])).elim
  · obtain ⟨hc, hj | hj⟩ := (witnessLineObject_nonzeroHom_iff k c a.1 j a.2).mp ⟨x ≫ h, hxh⟩
    · subst c
      subst j
      have := witnessLineObject_isIso_end k a.1 a.2 (x ≫ h) hxh
      have hz : (x ≫ h) ≫ s = 0 := by rw [Category.assoc, hhs, Limits.comp_zero]
      exact (hs ((cancel_epi (x ≫ h)).mp (hz.trans (Limits.comp_zero (f := x ≫ h)).symm))).elim
    · exact Or.inr (Prod.ext hc (by omega))

/-- The outgoing map of a successor cone is nonzero. Exactness at
the successor would otherwise make its identity factor backwards. -/
theorem witness_cone_nonzero_of_exact_at_second (b : Bool) (n : ℤ) (Z : Dₐ)
    (f : witnessLineObject k b n ⟶ witnessLineObject k b (n + 1))
    (g : witnessLineObject k b (n + 1) ⟶ Z)
    (hex : g = 0 → ∃ t : witnessLineObject k b (n + 1) ⟶ witnessLineObject k b n,
      t ≫ f = 𝟙 _) : ¬IsZero Z := by
  intro hZ
  obtain ⟨t, ht⟩ := hex (hZ.eq_of_tgt _ _)
  have ht₀ : t = 0 := by
    by_contra ht₀
    have hc := (witnessLineObject_nonzeroHom_iff k b b (n + 1) n).mp ⟨t, ht₀⟩
    rcases hc.2 with he | he <;> omega
  apply (witnessLineObject_indecomposable k b (n + 1)).1
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← ht, ht₀, zero_comp]

end Witness

end MO314570

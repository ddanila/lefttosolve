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

section TransportExactness

variable {C : Type u} {D : Type w} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- Apply a fully faithful functor to a morphism and identify its two endpoints. -/
noncomputable def transportHom (F : C ⥤ D) [F.Full] [F.Faithful]
    {A B : C} {X Y : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) : (A ⟶ B) ≃ (X ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (a.homCongr b)

@[simp]
theorem transportHom_zero (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    {A B : C} {X Y : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) :
    transportHom F a b (0 : A ⟶ B) = 0 := by
  change a.inv ≫ F.map (0 : A ⟶ B) ≫ b.hom = 0
  rw [F.map_zero, Limits.zero_comp, Limits.comp_zero]

omit [HasZeroMorphisms C] [HasZeroMorphisms D] in
@[simp]
theorem transportHom_id (F : C ⥤ D) [F.Full] [F.Faithful]
    {A : C} {X : D} (a : F.obj A ≅ X) : transportHom F a a (𝟙 A) = 𝟙 X := by
  change a.inv ≫ F.map (𝟙 A) ≫ a.hom = 𝟙 X
  rw [F.map_id, Category.id_comp, Iso.inv_hom_id]

omit [HasZeroMorphisms C] [HasZeroMorphisms D] in
theorem transportHom_comp (F : C ⥤ D) [F.Full] [F.Faithful]
    {A B L : C} {X Y Z : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) (c : F.obj L ≅ Z)
    (f : A ⟶ B) (g : B ⟶ L) :
    transportHom F a c (f ≫ g) = transportHom F a b f ≫ transportHom F b c g := by
  change a.homCongr c (F.map (f ≫ g)) = a.homCongr b (F.map f) ≫ b.homCongr c (F.map g)
  rw [F.map_comp, Iso.homCongr_comp a b c]

/-- Exactness on maps into a composable pair survives an ordinary
equivalence and arbitrary identifications of its endpoints. -/
theorem transportHom_exact (F : C ⥤ D) [F.IsEquivalence]
    {A B L : C} {X Y Z : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) (c : F.obj L ≅ Z)
    (f : A ⟶ B) (g : B ⟶ L)
    (hex : ∀ ⦃W : C⦄ (t : W ⟶ B), t ≫ g = 0 → ∃ s : W ⟶ A, s ≫ f = t)
    {V : D} (t : V ⟶ Y) (ht : t ≫ transportHom F b c g = 0) :
    ∃ s : V ⟶ X, s ≫ transportHom F a b f = t := by
  let v := F.objObjPreimageIso V
  let t' := (transportHom F v b).symm t
  have he : transportHom F v b t' = t := (transportHom F v b).apply_symm_apply t
  have hz : t' ≫ g = 0 := by
    apply (transportHom F v c).injective
    rw [transportHom_comp F v b c, he, ht, transportHom_zero]
  obtain ⟨s, hs⟩ := hex t' hz
  exact ⟨transportHom F v a s, by rw [← transportHom_comp F v a b, hs, he]⟩

end TransportExactness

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

/-- Transport a shift through an ordinary category equivalence. -/
noncomputable def transportedShiftBy {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ Dₐ) (n : ℤ) : Dₐ ≌ Dₐ :=
  E.symm.trans ((shiftEquiv C n).trans E)

/-- The transported unit shift. -/
noncomputable abbrev transportedShift {C : Type w} [Category C] [HasShift C ℤ] (E : C ≌ Dₐ) : Dₐ ≌ Dₐ :=
  transportedShiftBy k E 1

private noncomputable def transportedShiftByZeroIso {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ Dₐ) (X : Dₐ) : (transportedShiftBy k E 0).functor.obj X ≅ X :=
  E.functor.mapIso ((shiftFunctorZero C ℤ).app (E.inverse.obj X)) ≪≫ E.counitIso.app X

private noncomputable def transportedShiftByAddIso {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ Dₐ) (n m : ℤ) (X : Dₐ) :
    (transportedShiftBy k E (n + m)).functor.obj X ≅
      (transportedShiftBy k E m).functor.obj ((transportedShiftBy k E n).functor.obj X) :=
  E.functor.mapIso ((shiftFunctorAdd C n m).app (E.inverse.obj X) ≪≫
    (shiftFunctor C m).mapIso (E.unitIso.app ((shiftFunctor C n).obj (E.inverse.obj X))))

/-- When the unit shift translates a block by `d`, the integer shift
`n` translates the same block by `n*d`. -/
theorem transportedShiftBy_translation {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ Dₐ) (b : Bool) (d : ℤ)
    (h : ∀ z, Nonempty ((transportedShift k E).functor.obj (witnessLineObject k b z) ≅
      witnessLineObject k b (z + d))) (z n : ℤ) :
    Nonempty ((transportedShiftBy k E n).functor.obj (witnessLineObject k b z) ≅
      witnessLineObject k b (z + n * d)) := by
  let X := witnessLineObject k b z
  let F := (transportedShift k E).functor
  induction n using Int.induction_on with
  | zero =>
    simpa only [zero_mul, add_zero] using
      (show Nonempty ((transportedShiftBy k E 0).functor.obj X ≅ X) from ⟨transportedShiftByZeroIso k E X⟩)
  | succ j ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := h (z + (j : ℤ) * d)
    have hj : z + ((j : ℤ) + 1) * d = z + (j : ℤ) * d + d := by rw [add_mul, one_mul, add_assoc]
    rw [hj]
    exact ⟨transportedShiftByAddIso k E j 1 X ≪≫ F.mapIso e ≪≫ e'⟩
  | pred j ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := h (z + (-(j : ℤ) - 1) * d)
    have hj : z + (-(j : ℤ) - 1) * d + d = z + -(j : ℤ) * d := by
      rw [sub_mul, one_mul]
      abel
    rw [hj] at e'
    let e₀ := transportedShiftByAddIso k E (-(j : ℤ) - 1) 1 X
    have e₁ : (transportedShiftBy k E (-(j : ℤ))).functor.obj X ≅
        F.obj ((transportedShiftBy k E (-(j : ℤ) - 1)).functor.obj X) := by
      simpa only [sub_add_cancel] using e₀
    exact ⟨F.preimageIso (e₁.symm ≪≫ e ≪≫ e'.symm)⟩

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

set_option maxHeartbeats 800000 in
open Pretriangulated in
/-- The transported triangulation forces the shift to keep each block
and translate it by one or three positions. -/
theorem transportedShift_one_or_three {C : Type w} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (E : C ≌ Dₐ) :
    ∃ t : Bool → ℤ, (∀ b, t b = 1 ∨ t b = 3) ∧ ∀ b z,
      Nonempty ((transportedShift k E).functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k b (z + t b)) := by
  obtain ⟨π, t, ht⟩ := transportedShift_translates k E
  let F := E.functor
  have H (b : Bool) : π b = b ∧ (t b = 1 ∨ t b = 3) := by
    let X := witnessLineObject k b 0
    let Y := witnessLineObject k b 1
    let a : Bool × ℤ := (π b, t b)
    let eX := E.counitIso.app X
    let eY := E.counitIso.app Y
    obtain ⟨eU⟩ := ht b 0
    obtain ⟨eV⟩ := ht b 1
    change F.obj ((E.inverse.obj X)⟦(1 : ℤ)⟧) ≅
      witnessLineObject k (π b) (0 + t b) at eU
    change F.obj ((E.inverse.obj Y)⟦(1 : ℤ)⟧) ≅
      witnessLineObject k (π b) (1 + t b) at eV
    have eU' : F.obj ((E.inverse.obj X)⟦(1 : ℤ)⟧) ≅ witnessLineObject k a.1 a.2 := by
      simpa only [zero_add, a, Prod.fst, Prod.snd] using eU
    have eV' : F.obj ((E.inverse.obj Y)⟦(1 : ℤ)⟧) ≅ witnessLineObject k a.1 (a.2 + 1) := by
      simpa only [Int.add_comm, a, Prod.fst, Prod.snd] using eV
    obtain ⟨f, hf⟩ := (witnessLineObject_nonzeroHom_iff k b b 0 1).mpr ⟨rfl, Or.inr rfl⟩
    let f₀ : E.inverse.obj X ⟶ E.inverse.obj Y := (transportHom F eX eY).symm f
    have hf₀ : transportHom F eX eY f₀ = f := (transportHom F eX eY).apply_symm_apply f
    have hn₀ : f₀ ≠ 0 := by
      intro hz
      exact hf (hf₀.symm.trans (hz ▸ transportHom_zero F eX eY))
    obtain ⟨Z, g₀, h₀, hT⟩ := distinguished_cocone_triangle f₀
    let T := Triangle.mk f₀ g₀ h₀
    have hTd : T ∈ distTriang C := hT
    let eZ := Iso.refl (F.obj Z)
    let g := transportHom F eY eZ g₀
    let h := transportHom F eZ eU' h₀
    let s := transportHom F eU' eV' (f₀⟦(1 : ℤ)⟧')
    have hs : s ≠ 0 := by
      intro hz
      apply hn₀
      apply (shiftFunctor C (1 : ℤ)).zero_of_map_zero _
      apply (transportHom F eU' eV').injective
      exact hz.trans (transportHom_zero F eU' eV').symm
    have hfg : f ≫ g = 0 := by
      change f ≫ transportHom F eY eZ g₀ = 0
      rw [← hf₀, ← transportHom_comp F eX eY eZ,
        show f₀ ≫ g₀ = 0 from comp_distTriang_mor_zero₁₂ T hTd, transportHom_zero]
    have hhs : h ≫ s = 0 := by
      change transportHom F eZ eU' h₀ ≫ transportHom F eU' eV' (f₀⟦(1 : ℤ)⟧') = 0
      rw [← transportHom_comp F eZ eU' eV',
        show h₀ ≫ f₀⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ T hTd, transportHom_zero]
    have hex₂ (hg : g = 0) : ∃ v : Y ⟶ X, v ≫ f = 𝟙 Y := by
      have hh : 𝟙 Y ≫ transportHom F eY eZ g₀ = 0 := by rw [Category.id_comp]; exact hg
      obtain ⟨v, hv⟩ := transportHom_exact F eX eY eZ f₀ g₀
        (fun {W} x hx => let ⟨y, hy⟩ := T.coyoneda_exact₂ hTd x hx; ⟨y, hy.symm⟩) (𝟙 Y) hh
      exact ⟨v, hf₀ ▸ hv⟩
    have hex₃ (c j) (x : witnessLineObject k c j ⟶ F.obj Z) (hx : x ≫ h = 0) :
        ∃ y : witnessLineObject k c j ⟶ Y, y ≫ g = x :=
      transportHom_exact F eY eZ eU' g₀ h₀
        (fun {W} x hx => let ⟨y, hy⟩ := T.coyoneda_exact₃ hTd x hx; ⟨y, hy.symm⟩) x hx
    have hz := witness_cone_nonzero_of_exact_at_second k b 0 (F.obj Z) f g hex₂
    have hb := witness_shift_positions_of_cone_support k (F.obj Z) hz b 0 a
      (fun c j ⟨x, hx⟩ => witness_cone_support_of_exact k b 0 a (F.obj Z)
        f g h s hf hs hfg hhs hex₃ c j x hx)
    simpa only [zero_add] using hb
  exact ⟨t, fun b => (H b).2, fun b z => by simpa only [(H b).1] using ht b z⟩

end Witness

end MO314570

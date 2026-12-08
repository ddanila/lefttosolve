import OMAStatements.S_mo_260700
import GradedComplexes

namespace MO260700

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe u v
noncomputable section

private local instance : EssentiallySmall.{0} HomotopySpaces := homotopySpaces_essentiallySmall
abbrev SmallHomotopy := SmallModel.{0} HomotopySpaces
abbrev LiftedHomotopy := ULiftHom.{v} (ULift.{u} SmallHomotopy)

noncomputable def liftEquivalence : HomotopySpaces ≌ LiftedHomotopy.{u,v} :=
  (equivSmallModel HomotopySpaces).trans (ULiftHomULiftCategory.equiv SmallHomotopy)

private noncomputable abbrev liftFunctor :=
  (liftEquivalence.{u,v}).functor

local instance : Preadditive LiftedHomotopy.{u,v} :=
  Preadditive.ofFullyFaithful liftEquivalence.{u,v}.symm.fullyFaithfulFunctor

local instance : liftEquivalence.{u,v}.inverse.Additive :=
  liftEquivalence.{u,v}.symm.fullyFaithfulFunctor.additive_ofFullyFaithful

local instance : liftFunctor.{u,v}.Additive :=
  liftEquivalence.{u,v}.symm.additive_inverse_of_FullyFaithful

private abbrev IsoMorphisms := MorphismProperty.isomorphisms HomotopySpaces

local instance : liftFunctor.{u,v}.IsLocalization IsoMorphisms :=
  Functor.IsLocalization.of_isEquivalence _ _ le_rfl

local instance : IsoMorphisms.IsCompatibleWithShift ℤ where
  condition n := by
    ext X Y f
    change IsIso ((shiftFunctor HomotopySpaces n).map f) ↔ IsIso f
    exact ⟨fun h => letI := h; isIso_of_reflects_iso f (shiftFunctor HomotopySpaces n),
      fun h => letI := h; inferInstance⟩

local instance : HasShift LiftedHomotopy.{u,v} ℤ :=
  HasShift.localized liftFunctor IsoMorphisms ℤ

local instance : liftFunctor.{u,v}.CommShift ℤ :=
  Functor.CommShift.localized liftFunctor IsoMorphisms ℤ

local instance : IsoMorphisms.IsCompatibleWithTriangulation where
  compatible_with_triangulation T₁ T₂ h₁ h₂ a b ha hb fac := by
    let m := completeDistinguishedTriangleMorphism T₁ T₂ h₁ h₂ a b fac
    refine ⟨m.hom₃, ?_, ?_, ?_⟩
    · exact isIso₃_of_isIso₁₂ m h₁ h₂ ha hb
    · exact m.comm₂
    · exact m.comm₃

local instance : HasZeroObject LiftedHomotopy.{u,v} :=
  ⟨⟨liftFunctor.obj 0, liftFunctor.map_isZero (isZero_zero HomotopySpaces)⟩⟩

local instance : IsoMorphisms.HasLeftCalculusOfFractions where
  exists_leftFraction := by
    intro X Y φ
    let : IsIso φ.s := φ.hs
    exact ⟨{ Y' := Y, s := 𝟙 Y, f := inv φ.s ≫ φ.f, hs := by infer_instance }, by simp⟩
  ext := by
    intro X' X Y f g s hs he
    let : IsIso s := hs
    exact ⟨_, 𝟙 _, by infer_instance, by simpa using (cancel_epi s).mp he⟩

local instance (n : ℤ) : (shiftFunctor LiftedHomotopy.{u,v} n).Additive := by
  rw [Localization.functor_additive_iff liftFunctor IsoMorphisms]
  exact Functor.additive_of_iso (liftFunctor.commShiftIso n)

local instance : Pretriangulated LiftedHomotopy.{u,v} :=
  Triangulated.Localization.pretriangulated liftFunctor IsoMorphisms

local instance : liftFunctor.{u,v}.IsTriangulated :=
  Triangulated.Localization.isTriangulated_functor liftFunctor IsoMorphisms

local instance : IsTriangulated LiftedHomotopy.{u,v} :=
  Triangulated.Localization.isTriangulated liftFunctor IsoMorphisms

private def backToGraded : LiftedHomotopy.{u,v} ≌ GradedSpaces :=
  liftEquivalence.symm.trans inclusion.asEquivalence.symm

local instance : Limits.HasFiniteProducts LiftedHomotopy.{u,v} :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence backToGraded.functor⟩

local instance : Abelian LiftedHomotopy.{u,v} :=
  abelianOfEquivalence backToGraded.functor

private def liftedSplitting {S : ShortComplex LiftedHomotopy.{u,v}}
    (h : S.ShortExact) : S.Splitting := by
  letI := h.epi_g
  let F := backToGraded.{u,v}.functor
  let s := F.preimage (gradedSection (F.map S.g))
  apply ShortComplex.Splitting.ofExactOfSection S h.exact s _ h.mono_f
  apply F.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  change F.map (F.preimage (gradedSection (F.map S.g))) ≫ F.map S.g = _
  rw [F.map_preimage]
  exact gradedSection_comp (F.map S.g)

open OMA.S_mo_260700

private theorem extOneSubsingleton (X Y : LiftedHomotopy.{u,v}) : Subsingleton (Ext1 LiftedHomotopy.{u,v} X Y) := by
  constructor
  intro a b
  refine Quot.inductionOn a ?_
  intro e₁
  refine Quot.inductionOn b ?_
  intro e₂
  apply Quot.sound
  let s₁ := liftedSplitting e₁.shortExact
  let s₂ := liftedSplitting e₂.shortExact
  refine ⟨s₁.isoBinaryBiproduct.hom ≫ s₂.isoBinaryBiproduct.inv, ?_, ?_⟩
  · have h₁ : e₁.f ≫ s₁.isoBinaryBiproduct.hom = biprod.inl := by
      change e₁.f ≫ biprod.lift s₁.r e₁.g = biprod.inl
      apply biprod.hom_ext <;> simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.inl_fst, biprod.inl_snd]
      · exact s₁.f_r
      · exact e₁.zero
    rw [← Category.assoc, h₁]
    exact biprod.inl_desc _ _
  · have h₂ : s₂.isoBinaryBiproduct.inv ≫ e₂.g = biprod.snd := by
      change biprod.desc e₂.f s₂.s ≫ e₂.g = biprod.snd
      apply biprod.hom_ext'
      · rw [← Category.assoc, biprod.inl_desc, biprod.inl_snd]
        exact e₂.zero
      · rw [← Category.assoc, biprod.inr_desc, biprod.inr_snd]
        exact s₂.s_g
    rw [Category.assoc, h₂]
    exact biprod.lift_snd _ _

private def line : GradedSpaces := fun _ => FGModuleCat.of ℚ ℚ

private theorem line_id_ne_zero : (𝟙 line : line ⟶ line) ≠ 0 := by
  intro h
  have he := congrFun h (0 : ℤ)
  have := congrArg (fun f : line 0 ⟶ line 0 => f.hom.hom (1 : ℚ)) he
  change (1 : ℚ) = 0 at this
  exact one_ne_zero this

theorem _root_.OMA.disproof : ¬ (type_of% @OMA.S_mo_260700.main.{u,v}) := by
  intro h
  let T := LiftedHomotopy.{u,v}
  let I : T ⥤ T := 𝟭 T
  have admissible : IsAdmissible T I := by
    intro S hS
    refine ⟨0, ?_⟩
    exact splitting_distinguished (liftedSplitting hS)
  have closed : IsStableUnderExtension T I :=
    fun _ _ Z _ _ _ _ => ⟨Z, ⟨Iso.refl _⟩⟩
  let Y : T := liftFunctor.obj (inclusion.obj line)
  let X : T := Y⟦(1 : ℤ)⟧
  obtain ⟨φ, _, _, _, _, _, hb, _⟩ := h T T I admissible closed X Y
  obtain ⟨a, ha⟩ := hb.surjective (𝟙 X)
  obtain ⟨b, hb'⟩ := hb.surjective 0
  have hx : (𝟙 X) = 0 :=
    ha.symm.trans ((congrArg φ ((extOneSubsingleton X Y).elim a b)).trans hb')
  have hy : (𝟙 Y) = 0 := by
    apply (shiftFunctor T (1 : ℤ)).map_injective
    simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using hx
  apply line_id_ne_zero
  apply inclusion.map_injective
  apply liftFunctor.map_injective
  simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using hy

end

end MO260700

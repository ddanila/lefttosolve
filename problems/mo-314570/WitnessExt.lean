import «problems».«mo-314570».Witness

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject ModuleCat.Algebra

universe u v

section Coordinate

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Include one coordinate of a product, with zero in the other coordinate. -/
noncomputable def coordinateInclusion (b : Bool) : C ⥤ C × C :=
  if b then
    { obj := fun X => (0, X)
      map := fun f => (0, f)
      map_id := fun _ => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
      map_comp := fun _ _ => Prod.ext zero_comp.symm rfl }
  else
    { obj := fun X => (X, 0)
      map := fun f => (f, 0)
      map_id := fun _ => Prod.ext rfl ((isZero_zero C).eq_of_src _ _)
      map_comp := fun _ _ => Prod.ext rfl zero_comp.symm }

noncomputable def coordinateProjection (b : Bool) : C × C ⥤ C :=
  if b then CategoryTheory.Prod.snd C C else CategoryTheory.Prod.fst C C

instance coordinateInclusion_additive (b : Bool) : (coordinateInclusion C b).Additive where
  map_add := by
    intro X Y f g
    cases b
    · apply Prod.ext
      · rfl
      · change (0 : (0 : C) ⟶ 0) = 0 + 0
        rw [zero_add]
    · apply Prod.ext
      · change (0 : (0 : C) ⟶ 0) = 0 + 0
        rw [zero_add]
      · rfl

/-- Inclusion is left adjoint to projection because the other coordinate
has a unique morphism out of zero. -/
noncomputable def coordinateInclusion_left (b : Bool) :
    coordinateInclusion C b ⊣ coordinateProjection C b := by
  cases b
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := Prod.fst
            invFun := fun f => (f, 0)
            left_inv := fun f => Prod.ext rfl ((isZero_zero C).eq_of_src _ _)
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := ?_
        homEquiv_naturality_right := fun _ _ => rfl }
    intro X Y Z f g
    exact Prod.ext rfl (zero_comp).symm
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := Prod.snd
            invFun := fun f => (0, f)
            left_inv := fun f => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := ?_
        homEquiv_naturality_right := fun _ _ => rfl }
    intro X Y Z f g
    exact Prod.ext (zero_comp).symm rfl

/-- Projection is left adjoint to inclusion because the other coordinate
has a unique morphism into zero. -/
noncomputable def coordinateInclusion_right (b : Bool) :
    coordinateProjection C b ⊣ coordinateInclusion C b := by
  cases b
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := fun f => (f, 0)
            invFun := Prod.fst
            left_inv := fun _ => rfl
            right_inv := fun f => Prod.ext rfl ((isZero_zero C).eq_of_tgt _ _) }
        homEquiv_naturality_left_symm := fun _ _ => rfl
        homEquiv_naturality_right := ?_ }
    intro X Y Z f g
    exact Prod.ext rfl (zero_comp).symm
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := fun f => (0, f)
            invFun := Prod.snd
            left_inv := fun _ => rfl
            right_inv := fun f => Prod.ext ((isZero_zero C).eq_of_tgt _ _) rfl }
        homEquiv_naturality_left_symm := fun _ _ => rfl
        homEquiv_naturality_right := ?_ }
    intro X Y Z f g
    exact Prod.ext (zero_comp).symm rfl

end Coordinate

variable (k : Type u) [Field k]
local notation "Mₖ" => ModuleCat (OneArrow k)

noncomputable abbrev witnessBlock (b : Bool) : ModuleCat.{u} (OneArrow k) ⥤
    ModuleCat.{u} (OneArrow k × OneArrow k) :=
  coordinateInclusion Mₖ b ⋙ (productModuleEquivalence (OneArrow k)).functor

theorem witnessBlock_projective (b : Bool) (X : ModuleCat.{u} (OneArrow k)) (h : Projective X) :
    Projective ((witnessBlock k b).obj X) := by
  have : (coordinateProjection Mₖ b).IsLeftAdjoint := (coordinateInclusion_right Mₖ b).isLeftAdjoint
  have hP := (coordinateInclusion_left Mₖ b).map_projective X h
  exact ((productModuleEquivalence.{u,u} (OneArrow k)).map_projective_iff _).mpr hP

theorem witnessVertex_projective_target (b : Bool) : Projective (witnessVertex k (b, false)) := by
  cases b
  · exact witnessBlock_projective k false _ (arrowTargetSimple_projective k)
  · exact witnessBlock_projective k true _ (arrowTargetSimple_projective k)

/-- No edge of the Ext-quiver can leave a target vertex. -/
theorem witnessTargetExt_zero (b : Bool) (Y : ModuleCat.{u} (OneArrow k × OneArrow k)) :
    IsZero (((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj
      (.op (witnessVertex k (b, false)))).obj Y) := by
  have := witnessVertex_projective_target k b
  exact isZero_Ext_succ_of_projective (R := k) _ _ 0

theorem witnessBlock_shortExact (b : Bool) (S : ShortComplex (ModuleCat.{u} (OneArrow k)))
    (h : S.ShortExact) : (S.map (witnessBlock k b)).ShortExact := by
  have : (coordinateInclusion Mₖ b).IsLeftAdjoint := (coordinateInclusion_left Mₖ b).isLeftAdjoint
  have : (coordinateInclusion Mₖ b).IsRightAdjoint := (coordinateInclusion_right Mₖ b).isRightAdjoint
  exact h.map_of_exact _

theorem witnessTargetToSource_zero (b c : Bool)
    (f : witnessVertex k (b, false) ⟶ witnessVertex k (c, true)) : f = 0 := by
  let F := (productModuleEquivalence.{u,u} (OneArrow k)).functor
  have h : F.preimage f = 0 := by
    cases b <;> cases c
    · exact Prod.ext (targetToSource_eq_zero k _) ((isZero_zero Mₖ).eq_of_src _ _)
    · exact Prod.ext ((isZero_zero Mₖ).eq_of_tgt _ _) ((isZero_zero Mₖ).eq_of_src _ _)
    · exact Prod.ext ((isZero_zero Mₖ).eq_of_src _ _) ((isZero_zero Mₖ).eq_of_tgt _ _)
    · exact Prod.ext ((isZero_zero Mₖ).eq_of_src _ _) (targetToSource_eq_zero k _)
  have hf : F.map (F.preimage (X := pairVertex k (b, false))
      (Y := pairVertex k (c, true)) f) = f := F.map_preimage _
  apply hf.symm.trans
  rw [h, Functor.map_zero]
  rfl

section TwoTermResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C)

private noncomputable def presentationTerms : ℕ → C
  | 0 => S.X₂
  | 1 => S.X₁
  | _ + 2 => 0

private noncomputable def presentationDifferential :
    ∀ n : ℕ, presentationTerms S (n + 1) ⟶ presentationTerms S n
  | 0 => S.f
  | _ + 1 => 0

private noncomputable abbrev presentationComplex : ChainComplex C ℕ :=
  ChainComplex.of (presentationTerms S) (presentationDifferential S)
    (fun n => by cases n <;> exact zero_comp)

private theorem presentationComplex_exactAt_succ (hs : S.ShortExact) (n : ℕ) :
    (presentationComplex S).ExactAt (n + 1) := by
  cases n with
  | zero =>
    let D := presentationComplex S
    apply (D.exactAt_iff' 2 1 0 (by simp) (by simp)).mpr
    have hf : (D.sc' 2 1 0).f = 0 :=
      ChainComplex.of_d (presentationTerms S) (presentationDifferential S) 1
    apply ((D.sc' 2 1 0).exact_iff_mono hf).mpr
    have hg : (D.sc' 2 1 0).g = S.f :=
      ChainComplex.of_d (presentationTerms S) (presentationDifferential S) 0
    rw [hg]
    exact hs.mono_f
  | succ n => exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)

/-- A short exact sequence whose first two terms are projective gives
a projective resolution supported in degrees zero and one. -/
noncomputable def twoTermProjectiveResolution (hs : S.ShortExact)
    (h₁ : Projective S.X₁) (h₂ : Projective S.X₂) : ProjectiveResolution S.X₃ := by
  let D := presentationComplex S
  have hg : D.d 1 0 ≫ S.g = 0 := by
    have hf : D.d 1 0 = S.f := ChainComplex.of_d _ _ 0
    exact congrArg (fun f : S.X₁ ⟶ S.X₂ => f ≫ S.g) hf |>.trans S.zero
  let G := (D.toSingle₀Equiv S.X₃).symm ⟨S.g, hg⟩
  refine { complex := D, projective := ?_, π := G, quasiIso := ?_ }
  · intro n
    cases n with
    | zero => exact h₂
    | succ n =>
      cases n with
      | zero => exact h₁
      | succ _ => exact (isZero_zero C).projective
  · apply (quasiIso_iff G).mpr
    intro n
    cases n with
    | succ n =>
      exact (quasiIsoAt_iff_exactAt G (n + 1)
        (presentationComplex_exactAt_succ S hs n)).mpr
          (ChainComplex.exactAt_succ_single_obj _ _)
    | zero =>
      let U := (ChainComplex.single₀ C).obj S.X₃
      let t := (HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map G
      rw [quasiIsoAt_iff' G 1 0 0 (by simp) (by simp)]
      change ShortComplex.QuasiIso t
      have hD : (D.sc' 1 0 0).g = 0 := D.shape 0 0 (by simp)
      have hUf : (U.sc' 1 0 0).f = 0 := HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 S.X₃ _ _
      have hUg : (U.sc' 1 0 0).g = 0 := HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 S.X₃ _ _
      apply (ShortComplex.quasiIso_iff_isIso_descOpcycles t hD hUf hUg).mpr
      have hπ : t.τ₂ = S.g := by
        change G.f 0 = S.g
        exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := D) (X := S.X₃) S.g hg
      let q := (D.sc' 1 0 0).descOpcycles t.τ₂ (by rw [← t.comm₁₂, hUf, comp_zero])
      have hcol : IsColimit (CokernelCofork.ofπ t.τ₂
          (show (D.sc' 1 0 0).f ≫ t.τ₂ = 0 by rw [← t.comm₁₂, hUf, comp_zero])) := by
        have hf : (D.sc' 1 0 0).f = S.f :=
          ChainComplex.of_d (presentationTerms S) (presentationDifferential S) 0
        have transport (d : S.X₁ ⟶ S.X₂) (p : S.X₂ ⟶ S.X₃)
            (hd : d = S.f) (hp : p = S.g) (w : d ≫ p = 0) :
            IsColimit (CokernelCofork.ofπ p w) := by
          subst d p
          exact hs.gIsCokernel
        exact transport _ _ hf hπ _
      let hc := (D.sc' 1 0 0).opcyclesIsCokernel
      let e := hc.coconePointUniqueUpToIso hcol
      have he : q = e.hom := by
        apply (cancel_epi (D.sc' 1 0 0).pOpcycles).mp
        rw [ShortComplex.p_descOpcycles]
        exact (hc.comp_coconePointUniqueUpToIso_hom hcol WalkingParallelPair.one).symm
      change IsIso q
      rw [he]
      infer_instance

end TwoTermResolution


/-- In degree one the resolution contributes only maps from a target
vertex. All such maps to a source vertex vanish. -/
theorem witnessSourceExtSource_zero (b c : Bool) :
    IsZero (((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj
      (.op (witnessVertex k (b, true)))).obj (witnessVertex k (c, true))) := by
  let T := (arrowSimpleSequence k).map (witnessBlock k b)
  let Y := witnessVertex k (c, true)
  have h₁ : T.X₁ = witnessVertex k (b, false) := by cases b <;> rfl
  have h₃ : T.X₃ = witnessVertex k (b, true) := by cases b <;> rfl
  let P := twoTermProjectiveResolution T (witnessBlock_shortExact k b _ (arrowSimpleSequence_shortExact k))
    (witnessBlock_projective k b _ (arrowTargetSimple_projective k))
    (witnessBlock_projective k b _ (arrowIdentity_projective k))
  rw [← h₃]
  apply IsZero.of_iso _ (P.isoExt 1 Y)
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  rw [HomologicalComplex.exactAt_iff]
  apply ShortComplex.exact_of_isZero_X₂
  change IsZero (ModuleCat.of k (T.X₁ ⟶ Y))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  rw [h₁]
  exact witnessTargetToSource_zero k b c

private noncomputable abbrev witnessExt (X Y : ModuleCat.{u} (OneArrow k × OneArrow k)) :=
  (((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj (.op X)).obj Y)

private noncomputable def witnessExtIso {X X' Y Y' : ModuleCat.{u} (OneArrow k × OneArrow k)}
    (e : X ≅ X') (f : Y ≅ Y') : witnessExt k X Y ≅ witnessExt k X' Y' :=
  ((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).mapIso e.symm.op).app Y ≪≫
    ((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj (.op X')).mapIso f

/-- Every nonzero Ext¹ edge goes from a source to a target, so two
consecutive edges are impossible. -/
theorem witnessExt_no_two (X Y Z : ModuleCat.{u} (OneArrow k × OneArrow k))
    [Simple X] [Simple Y] (hXY : ¬IsZero (witnessExt k X Y))
    (hYZ : ¬IsZero (witnessExt k Y Z)) : False := by
  obtain ⟨⟨b, s⟩, ⟨e⟩⟩ := witnessVertex_exhaustive k X
  obtain ⟨⟨c, t⟩, ⟨f⟩⟩ := witnessVertex_exhaustive k Y
  cases t
  · exact hYZ ((witnessTargetExt_zero k c Z).of_iso (witnessExtIso k f (Iso.refl Z)))
  · cases s
    · exact hXY ((witnessTargetExt_zero k b _).of_iso (witnessExtIso k e f))
    · exact hXY ((witnessSourceExtSource_zero k b c).of_iso (witnessExtIso k e f))

end MO314570

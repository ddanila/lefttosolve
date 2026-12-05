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

end MO314570

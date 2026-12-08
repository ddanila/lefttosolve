import OMAStatements.S_mo_260700
import GradedComplexes

namespace MO260700

open OMA.S_mo_260700 CategoryTheory Limits
open scoped CategoryTheory

private theorem extOneSubsingleton (X Y : GradedSpaces) : Subsingleton (Ext1 GradedSpaces X Y) := by
  constructor
  intro a b
  refine Quot.inductionOn a ?_
  intro e₁
  refine Quot.inductionOn b ?_
  intro e₂
  apply Quot.sound
  let s₁ := splitExact e₁.shortExact
  let s₂ := splitExact e₂.shortExact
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

theorem disproofAtModuleUniverses : ¬ (type_of% @OMA.S_mo_260700.main.{1,0}) := by
  intro h
  have admissible : IsAdmissible GradedSpaces inclusion :=
    fun S hS => ⟨0, splitExact_distinguished S hS⟩
  have closed : IsStableUnderExtension GradedSpaces inclusion :=
    fun _ _ Z _ _ _ _ => Functor.EssSurj.mem_essImage inclusion Z
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage inclusion (inclusion.obj line⟦(1 : ℤ)⟧)
  obtain ⟨φ, ψ, _, _, _, _, hb, _⟩ := h HomotopySpaces GradedSpaces inclusion
    admissible closed X line
  obtain ⟨a, ha⟩ := hb.surjective e.hom
  obtain ⟨b, hb'⟩ := hb.surjective 0
  have he : e.hom = 0 := ha.symm.trans ((congrArg φ ((extOneSubsingleton X line).elim a b)).trans hb')
  apply line_id_ne_zero
  apply inclusion.map_injective
  have hz : (𝟙 (inclusion.obj line⟦(1 : ℤ)⟧)) = 0 := by
    rw [← e.inv_hom_id, he]
    simp
  have hz' : (𝟙 (inclusion.obj line)) = 0 := by
    apply (shiftFunctor HomotopySpaces (1 : ℤ)).map_injective
    simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using hz
  simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using hz'

end MO260700

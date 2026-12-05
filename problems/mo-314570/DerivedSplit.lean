import Mathlib

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Lift the two terms of a projective presentation of one cohomology
object to cycles and to the preceding term of the cochain complex. -/
theorem liftCohomologyPresentation (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} [Projective P₀] [Projective P₁]
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0) :
    ∃ (a : P₀ ⟶ K.cycles n) (b : P₁ ⟶ K.X (n - 1)),
      a ≫ K.homologyπ n = p ∧ b ≫ K.toCycles (n - 1) n = i ≫ a := by
  let a := Projective.factorThru p (K.homologyπ n)
  have ha : a ≫ K.homologyπ n = p := Projective.factorThru_comp _ _
  let S := ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n - 1) n)
  have hp : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have he : S.Exact :=
    S.exact_of_g_is_cokernel (K.homologyIsCokernel (n - 1) n hp)
  let d := kernel.lift S.g S.f S.zero
  have : Epi d := S.exact_iff_epi_kernel_lift.mp he
  have hi : (i ≫ a) ≫ S.g = 0 := by
    change (i ≫ a) ≫ K.homologyπ n = 0
    rw [Category.assoc, ha, h]
  let b := Projective.factorThru (kernel.lift S.g (i ≫ a) hi) d
  refine ⟨a, b, ha, ?_⟩
  change b ≫ S.f = i ≫ a
  calc
    b ≫ S.f = (b ≫ d) ≫ kernel.ι S.g := by
      rw [Category.assoc, show d ≫ kernel.ι S.g = S.f from kernel.lift_ι _ _ _]
    _ = i ≫ a := by
      rw [show b ≫ d = kernel.lift S.g (i ≫ a) hi from Projective.factorThru_comp _ _]
      exact kernel.lift_ι _ _ _

/-- The projective presentation of one cohomology object maps to the
original cochain complex. -/
theorem doublePresentationToComplex (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} [Projective P₀] [Projective P₁]
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0)
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) :
    ∃ F : HomologicalComplex.double i hn ⟶ K,
      ∃ a : P₀ ⟶ K.cycles n,
        a ≫ K.homologyπ n = p ∧
        ∀ hne : n - 1 ≠ n,
          F.f n = (HomologicalComplex.doubleXIso₁ i hn hne).hom ≫ a ≫ K.iCycles n := by
  obtain ⟨a, b, ha, hb⟩ := liftCohomologyPresentation K n i p h
  have hne : n - 1 ≠ n := by omega
  have comm : b ≫ K.d (n - 1) n = i ≫ a ≫ K.iCycles n := by
    rw [← K.toCycles_i (n - 1) n, ← Category.assoc, hb, Category.assoc]
  let F := HomologicalComplex.mkHomFromDouble hn hne b (a ≫ K.iCycles n) comm
    (fun j _ => by rw [Category.assoc, K.iCycles_d, comp_zero])
  exact ⟨F, a, ha, fun _ => HomologicalComplex.mkHomFromDouble_f₁ _ _ _ _ _ _⟩

/-- The comparison from a two-term presentation induces the given
cokernel isomorphism in its final degree. -/
theorem doublePresentation_homologyMap_isIso (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p h)) (hn : (ComplexShape.up ℤ).Rel (n - 1) n)
    (hne : n - 1 ≠ n) (F : HomologicalComplex.double i hn ⟶ K)
    (a : P₀ ⟶ K.cycles n) (ha : a ≫ K.homologyπ n = p)
    (hF : F.f n = (HomologicalComplex.doubleXIso₁ i hn hne).hom ≫ a ≫ K.iCycles n) :
    IsIso (HomologicalComplex.homologyMap F n) := by
  let D := HomologicalComplex.double i hn
  let e₀ : D.X (n - 1) ≅ P₁ := HomologicalComplex.doubleXIso₀ i hn
  let e₁ : D.X n ≅ P₀ := HomologicalComplex.doubleXIso₁ i hn hne
  have hn' : (ComplexShape.up ℤ).next n = n + 1 := by simp
  have hz : D.d n (n + 1) = 0 :=
    HomologicalComplex.double_d_eq_zero₀ i hn n (n + 1) hne.symm
  let c := D.iCyclesIso n (n + 1) hn' hz
  let e : P₀ ≅ D.cycles n := e₁.symm ≪≫ c.symm
  have hi : e.hom ≫ D.iCycles n = e₁.inv := by
    change (e₁.inv ≫ c.inv) ≫ D.iCycles n = e₁.inv
    rw [Category.assoc, ← D.iCyclesIso_hom n (n + 1) hn' hz, c.inv_hom_id, Category.comp_id]
  have hd : e₀.inv ≫ D.toCycles (n - 1) n = i ≫ e.hom := by
    apply (cancel_mono (D.iCycles n)).mp
    rw [Category.assoc, D.toCycles_i, Category.assoc, hi]
    change e₀.inv ≫ (HomologicalComplex.double i hn).d (n - 1) n = _
    rw [HomologicalComplex.double_d i hn hne]
    change e₀.inv ≫ e₀.hom ≫ i ≫ e₁.inv = i ≫ e₁.inv
    simp
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have hcol := CokernelCofork.isColimitOfIsColimitOfIff
    (D.homologyIsCokernel (n - 1) n hprev) i e (fun {W} (m : D.cycles n ⟶ W) => by
      have hh : e₀.inv ≫ (D.toCycles (n - 1) n ≫ m) = i ≫ e.hom ≫ m := by
        rw [← Category.assoc, hd, Category.assoc]
      constructor
      · intro hzero
        rw [← hh, hzero, comp_zero]
      · intro hzero
        apply (cancel_epi e₀.inv).mp
        rw [hh, hzero, comp_zero])
  have hc : e.hom ≫ HomologicalComplex.cyclesMap F n = a := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, hi, hF]
    change e₁.inv ≫ e₁.hom ≫ a ≫ K.iCycles n = a ≫ K.iCycles n
    simp
  have hcomp : (e.hom ≫ D.homologyπ n) ≫ HomologicalComplex.homologyMap F n = p := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, hc, ha]
  let J := hcol.coconePointUniqueUpToIso hp
  have hJ : (e.hom ≫ D.homologyπ n) ≫ J.hom = p :=
    hcol.comp_coconePointUniqueUpToIso_hom hp WalkingParallelPair.one
  have hEq : HomologicalComplex.homologyMap F n = J.hom :=
    (cancel_epi (e.hom ≫ D.homologyπ n)).mp (hcomp.trans hJ.symm)
  rw [hEq]
  infer_instance

/-- A two-term presentation with monic differential is exact in every
degree except possibly the degree of its cokernel. -/
theorem doublePresentation_exactAt_off (n : ℤ) {P₀ P₁ : C} (i : P₁ ⟶ P₀) [Mono i]
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) (m : ℤ) (hm : m ≠ n) :
    (HomologicalComplex.double i hn).ExactAt m := by
  let D := HomologicalComplex.double i hn
  by_cases h : m = n - 1
  · subst m
    have hne : n - 1 ≠ n := by omega
    let S := D.sc' (n - 1 - 1) (n - 1) n
    apply (D.exactAt_iff' (n - 1 - 1) (n - 1) n (by simp) (by simp)).mpr
    have hf : S.f = 0 := HomologicalComplex.double_d_eq_zero₀ i hn _ _ (by omega)
    apply (S.exact_iff_mono hf).mpr
    change Mono ((HomologicalComplex.double i hn).d (n - 1) n)
    rw [HomologicalComplex.double_d i hn hne]
    infer_instance
  · exact HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_double_X i hn m h hm)

end MO314570

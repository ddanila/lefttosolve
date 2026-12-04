import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

namespace MO300462

open CategoryTheory DirectSum

universe u

variable {R : Type u} [Ring R] {ι : Type u}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem directSum_hasProjectiveDimensionLE (d : ℕ) :
    ∀ (M : ι → ModuleCat.{u} R),
      (∀ i, HasProjectiveDimensionLE (M i) d) →
      HasProjectiveDimensionLE (ModuleCat.of R (⨁ i, M i)) d := by
  induction d with
  | zero =>
    intro M h
    rw [← projective_iff_hasProjectiveDimensionLE_zero]
    have (i : ι) : Module.Projective R (M i) := by
      let : Projective (M i) := (projective_iff_hasProjectiveDimensionLE_zero (M i)).mpr (h i)
      infer_instance
    infer_instance
  | succ d ih =>
    intro M h
    let P (i : ι) := Projective.over (M i)
    let e (i : ι) : P i →ₗ[R] M i := (Projective.π (M i)).hom
    have surj (i : ι) : Function.Surjective (e i) :=
      (ModuleCat.epi_iff_surjective (Projective.π (M i))).mp inferInstance
    let N (i : ι) := ModuleCat.of R (e i).ker
    have hker (i : ι) : HasProjectiveDimensionLE (N i) d :=
      ((LinearMap.shortExact_shortComplexKer (surj i)).hasProjectiveDimensionLT_X₃_iff
        d (Projective.projective_over (M i))).mp (h i)
    let f := DirectSum.lmap (fun i => (e i).ker.subtype)
    let g := DirectSum.lmap e
    have w : g.comp f = 0 := by
      ext x i
      exact LinearMap.mem_ker.mp (x i).property
    let S := ModuleCat.shortComplexOfCompEqZero f g w
    have hS : S.ShortExact := by
      refine {
        exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_,
        mono_f := ?_, epi_g := ?_ }
      · change f.range = g.ker
        rw [DirectSum.range_lmap, DirectSum.ker_lmap]
        simp only [Submodule.range_subtype]
      · exact (ModuleCat.mono_iff_injective _).mpr
          ((DirectSum.lmap_injective _).mpr fun i => (e i).ker.injective_subtype)
      · exact (ModuleCat.epi_iff_surjective _).mpr ((DirectSum.lmap_surjective _).mpr surj)
    have (i : ι) : Module.Projective R (P i) := by
      let : Projective (P i) := Projective.projective_over (M i)
      infer_instance
    exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr (ih N hker)

end MO300462

import BimoduleTotalExact
import ResolutionOfExactAugmentation

namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

private abbrev resolutionTermGroup (n : ℕ) : AddCommGroup (resolutionTerm K n) :=
  @DFinsupp.addCommGroup (Bidegree n) (resolutionCorner K n) fun p =>
    (BimoduleProjective K (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)).addCommGroup

abbrev resolutionObject (n : ℕ) : ModuleCat.{u} (Enveloping K) :=
  @ModuleCat.of (Enveloping K) _ (resolutionTerm K n) (resolutionTermGroup K n)
    (DFinsupp.module (γ := Enveloping K) (β := resolutionCorner K n))

set_option maxHeartbeats 1000000 in
noncomputable def resolutionDifferential (n : ℕ) :
    resolutionObject K (n + 1) ⟶ resolutionObject K n :=
  ConcreteCategory.ofHom (C := ModuleCat (Enveloping K))
    (X := resolutionObject K (n + 1)) (Y := resolutionObject K n)
    (totalDifferential K n)

set_option maxHeartbeats 1000000 in
noncomputable def resolutionAugmentation : resolutionObject K 0 ⟶ simpleBimodule K :=
  ConcreteCategory.ofHom (C := ModuleCat (Enveloping K))
    (X := resolutionObject K 0) (Y := simpleBimodule K) (totalAugmentation K)

private theorem resolutionDifferential_sq (n : ℕ) :
    resolutionDifferential K (n + 1) ≫ resolutionDifferential K n = 0 := by
  apply ModuleCat.hom_injective
  exact LinearMap.ext (totalDifferential_sq K n)

private theorem resolutionAugmentation_zero :
    resolutionDifferential K 0 ≫ resolutionAugmentation K = 0 := by
  apply ModuleCat.hom_injective
  exact LinearMap.ext (totalAugmentation_annihilates K)

set_option maxHeartbeats 800000 in
noncomputable def bimoduleResolution : ProjectiveResolution (simpleBimodule K) := by
  let : Epi (resolutionAugmentation K) :=
    (ModuleCat.epi_iff_surjective _).mpr (totalAugmentation_surjective K)
  refine resolutionOfExactAugmentation (resolutionObject K) (fun n => ?_)
    (resolutionDifferential K) (resolutionDifferential_sq K) (fun n => ?_)
    (resolutionAugmentation K) (resolutionAugmentation_zero K) ?_
  · have : Module.Projective (Enveloping K) (resolutionObject K n) :=
      resolutionTerm_projective K n
    exact (resolutionObject K n).projective_of_categoryTheory_projective
  · exact ModuleCat.shortComplex_exact _ (totalDifferential_exact K n)
  · exact ModuleCat.shortComplex_exact _ (totalAugmentation_exact K)

theorem bimoduleResolution_object (n : ℕ) :
    (bimoduleResolution K).complex.X n = resolutionObject K n := rfl

theorem bimoduleResolution_differential (n : ℕ) :
    (bimoduleResolution K).complex.d (n + 1) n = resolutionDifferential K n :=
  ChainComplex.of_d (resolutionObject K) (resolutionDifferential K) n

end MO300462

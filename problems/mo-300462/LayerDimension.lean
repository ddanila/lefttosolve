import VertexCharacter
import IntervalDimension
import DirectSumDimension

namespace MO300462

open CategoryTheory DirectSum

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem supported_hasProjectiveDimensionLE (X : ModuleCat.{u} (OppositeAlgebra K))
    (q : Vertex) (hq : ∀ x : X, MulOpposite.op (vertexUnit K q) • x = x) :
    HasProjectiveDimensionLE X 4 := by
  classical
  let R := OppositeAlgebra K
  let : Module K X := Module.compHom X (algebraMap K R)
  let : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let χ := oppositeVertexCharacter K q
  let : Module R K := Module.compHom K χ.toRingHom
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_smul fun c x => by
    change χ (algebraMap K R c) • x = c • x
    rw [χ.commutes]
    rfl
  have hv : vertexEnd K q (1 : K) = 1 := by
    change vertexCharacter K q (vertexUnit K q) * 1 = 1
    rw [vertexCharacter_unit, one_mul]
  have hnil : (arrowEnd K : Module.End K K) ^ (0 + 1) = 0 := by
    rw [Nat.zero_add, pow_one]
    apply LinearMap.ext
    intro x
    change vertexCharacter K q (arrowSum K) * x = 0
    rw [vertexCharacter_arrow, zero_mul]
  have hspan : Submodule.span K {x : K | ∃ n ≤ 0,
      (arrowEnd K ^ n : Module.End K K) (1 : K) = x} = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have h1 : (1 : K) ∈ Submodule.span K {x : K | ∃ n ≤ 0,
        (arrowEnd K ^ n : Module.End K K) (1 : K) = x} :=
      Submodule.subset_span ⟨0, le_rfl, by simp⟩
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ x h1
  have hp := interval_hasProjectiveDimensionLE K 7 q 0 K (by omega) 1 hv
    (by simp) hnil hspan
  have hp4 : HasProjectiveDimensionLE (ModuleCat.of R K) 4 := by
    let : HasProjectiveDimensionLE (ModuleCat.of R K) (intervalSteps 7 q 0) := hp
    have hle : intervalSteps 7 q 0 ≤ 4 := intervalSteps_le_four q 0
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R K) (intervalSteps 7 q 0 + 1) 5 (by omega)
  let b := Module.Basis.ofVectorSpace K X
  let ι := Module.Basis.ofVectorSpaceIndex K X
  let φ : X ≃ₗ[K] (⨁ _ : ι, K) := b.repr.trans (finsuppLequivDFinsupp K)
  let e : X ≃ₗ[R] (⨁ _ : ι, K) :=
    { φ.toAddEquiv with
      map_smul' := fun a x => by
        change φ (a • x) = a • φ x
        rw [supported_smul K q hq]
        apply DFinsupp.ext
        intro i
        rw [φ.map_smul]
        rfl }
  let : HasProjectiveDimensionLE (ModuleCat.of R (⨁ _ : ι, K)) 4 :=
    directSum_hasProjectiveDimensionLE 4 (fun _ : ι => ModuleCat.of R K) fun _ => hp4
  exact hasProjectiveDimensionLT_of_iso e.symm.toModuleIso _

end MO300462

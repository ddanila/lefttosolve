import IntervalDimension
import DualExact

namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem intervalDual_hasInjectiveDimensionLE (fuel : ℕ) :
    ∀ (i : Vertex) (last : ℕ) (M : Type u) [AddCommGroup M] [Module K M]
      [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M],
      7 ≤ i.val + fuel →
      ∀ v : M, vertexEnd K i v = v →
      (arrowEnd K ^ last : Module.End K M) v ≠ 0 →
      (arrowEnd K : Module.End K M) ^ (last + 1) = 0 →
      Submodule.span K {x | ∃ n ≤ last, (arrowEnd K ^ n : Module.End K M) v = x} = ⊤ →
      HasInjectiveDimensionLE (ModuleCat.of (OppositeAlgebra K) (Module.Dual K M))
        (intervalSteps fuel i last) := by
  induction fuel with
  | zero =>
    intro i last M _ _ _ _ h
    have := i.isLt
    omega
  | succ fuel ih =>
    intro i last M _ _ _ _ hfuel v hv htop hnil hspan
    let e := vertexEvaluation K i v
    have hsurj := vertexEvaluation_surjective K i v last hv hspan
    unfold intervalSteps
    by_cases h : last + 1 < lengths i
    · rw [dif_pos h]
      let j : PathIndex i := ⟨tailStart i last h, tailStart_allowed i last h⟩
      obtain ⟨w, hw, hwtop, hwnil, hwspan⟩ := tail_is_chain K i v hv last htop hnil j rfl
      have hfuel' : 7 ≤ j.val.val + fuel := by
        change 7 ≤ i.val + last + 1 + fuel
        omega
      have hker := ih j.val (lengths i - (last+2)) (↥e.ker) hfuel' w hw hwtop hwnil hwspan
      have hshort := dualKernelComplex_shortExact K e hsurj
      exact (hshort.hasInjectiveDimensionLT_X₃_iff _ (vertexProjectiveDual_injective K i)).1 hker
    · rw [dif_neg h]
      change HasInjectiveDimensionLT (ModuleCat.of (OppositeAlgebra K) (Module.Dual K M)) 1
      rw [← injective_iff_hasInjectiveDimensionLT_one]
      have hker := vertexEvaluation_kernel_eq_bot K i v hv last htop hnil (by omega)
      have hinj := LinearMap.ker_eq_bot.mp hker
      let f := reflectedDualMap K e
      let iso := (LinearEquiv.ofBijective f
        ⟨reflectedDualMap_injective K e hsurj, reflectedDualMap_surjective K e hinj⟩).toModuleIso
      exact Injective.of_iso iso.symm (vertexProjectiveDual_injective K i)

end MO300462

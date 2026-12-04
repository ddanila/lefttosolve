import ReflectedInterval
import IntervalDualDimension

namespace MO300462

open CategoryTheory
open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem indecomposable_dimension_sum_le_four
    (X : ModuleCat.{u} (OppositeAlgebra K)) (hX : IsIndecomposable X) :
    projectiveDimension X + injectiveDimension X ≤ 4 := by
  let R := OppositeAlgebra K
  let _ : Module K X := Module.compHom X (algebraMap K R)
  let _ : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨last, start, finish, b, hf, hall, hg, ha⟩ := indecomposable_interval_basis K X hX
  have hlen : last < lengths start := by have := hall.2; omega
  have hthree : last < 3 := hlen.trans_le ((show ∀ i : Vertex, lengths i ≤ 3 by decide) start)
  obtain ⟨v, hv, ht, hn, hs⟩ := interval_basis_chain K last start b hg ha
  have hpd : projectiveDimension X ≤ intervalSteps 7 start last :=
    (projectiveDimension_le_iff X _).mpr
      (interval_hasProjectiveDimensionLE K 7 start last X (by omega) v hv ht hn hs)
  obtain ⟨w, hw, hwt, hwn, hws⟩ := reflected_interval_basis K last start finish hf b hg ha
  have hdr := intervalDual_hasInjectiveDimensionLE K 7 finish.rev last (Module.Dual K X)
    (by omega) w hw hwt hwn hws
  let _ := hdr
  let _ : Module.Finite K X := Module.Finite.of_basis b
  let e := (reflectedDualEvalEquiv K (M := X)).toModuleIso
  have hid : injectiveDimension X ≤ intervalSteps 7 finish.rev last :=
    (injectiveDimension_le_iff X _).mpr (hasInjectiveDimensionLT_of_iso e.symm _)
  have he : finish.rev = reflectedStart start last := by
    apply Fin.ext
    simp [reflectedStart, hf]
  rw [he] at hid
  have hsum := intervalSteps_pair_le_four start ⟨last, hthree⟩ hlen
  refine (add_le_add hpd hid).trans ?_
  exact_mod_cast hsum

open scoped ModuleCat in
theorem indecomposable_dimension_sup_le_four :
    (⨆ X : {N : ModuleCat.{u} (OppositeAlgebra K) //
        Module.Finite K N ∧ IsIndecomposable N},
      projectiveDimension X.1 + injectiveDimension X.1) ≤ 4 := by
  apply iSup_le
  intro X
  exact indecomposable_dimension_sum_le_four K X.1 X.2.2

end MO300462

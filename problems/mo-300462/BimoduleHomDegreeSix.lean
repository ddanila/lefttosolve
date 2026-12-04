import BimoduleTotalDifferential

namespace MO300462

open TensorProduct DirectSum OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000 in
theorem degreeSix_hom_zero
    (f : resolutionTerm K 6 →ₗ[Enveloping K] regularBimodule K (CounterexampleAlgebra K)) :
    f = 0 := by
  apply DFinsupp.lhom_ext
  intro p x
  have hn : ¬ Allowed (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1) := by
    intro h
    have hm : p.val ∈ nonzeroCorners 6 := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property, h⟩
    rw [nonzeroCorners_six] at hm
    exact Finset.notMem_empty _ hm
  let g := f.comp (DirectSum.lof (Enveloping K) _ (resolutionCorner K 6) p)
  have hg := bimoduleHom_zero_of_forbidden K _ _ hn g
  exact congrArg (fun l : resolutionCorner K 6 p →ₗ[Enveloping K]
    regularBimodule K (CounterexampleAlgebra K) => l x) hg

end MO300462

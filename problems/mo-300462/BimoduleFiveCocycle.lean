import BimoduleHomDegreeSix
import BimoduleTotalBasis

namespace MO300462

open TensorProduct DirectSum OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

def selectedDegreeFive : Bidegree 5 := ⟨(2, 3), rfl⟩
def otherDegreeFive : Bidegree 5 := ⟨(3, 2), rfl⟩

noncomputable def fiveCocycle :
    resolutionTerm K 5 →ₗ[Enveloping K] regularBimodule K (CounterexampleAlgebra K) :=
  (bimoduleEvaluation K 2 3 (M := regularBimodule K (CounterexampleAlgebra K))
    (imageUnit K 2 3 (by decide))).comp
    (DirectSum.component (Enveloping K) _ (resolutionCorner K 5) selectedDegreeFive)

theorem fiveCocycle_closed : (fiveCocycle K).comp (totalDifferential K 5) = 0 :=
  degreeSix_hom_zero K _

set_option maxHeartbeats 800000 in
theorem fiveCocycle_selected :
    (show CounterexampleAlgebra K from fiveCocycle K (DirectSum.lof (Enveloping K) _
      (resolutionCorner K 5) selectedDegreeFive (bimoduleGenerator K 2 3))) =
    imageUnit K 2 3 (by decide) := by
  let v : regularBimodule K (CounterexampleAlgebra K) := imageUnit K 2 3 (by decide)
  let f := bimoduleEvaluation K 2 3 v
  have hp := DirectSum.component.lof_self (Enveloping K) (M := resolutionCorner K 5)
    selectedDegreeFive (bimoduleGenerator K 2 3)
  exact (congrArg f hp).trans
    (bimoduleEvaluation_generator K 2 3 v ((regular_diagonal_action K 2 3 v).trans
      (regular_corner_path K 2 3 (by decide))))

set_option maxHeartbeats 800000 in
theorem fiveCocycle_other :
    (show CounterexampleAlgebra K from fiveCocycle K (DirectSum.lof (Enveloping K) _
      (resolutionCorner K 5) otherDegreeFive (bimoduleGenerator K 3 4))) = 0 := by
  let v : regularBimodule K (CounterexampleAlgebra K) := imageUnit K 2 3 (by decide)
  let f := bimoduleEvaluation K 2 3 v
  have hp : DirectSum.component (Enveloping K) _ (resolutionCorner K 5) selectedDegreeFive
      (DirectSum.lof (Enveloping K) _ (resolutionCorner K 5) otherDegreeFive
        (bimoduleGenerator K 3 4)) = 0 := by
    let g : resolutionCorner K 5 otherDegreeFive := bimoduleGenerator K 3 4
    exact (DirectSum.component.of (Enveloping K) (M := resolutionCorner K 5)
      selectedDegreeFive otherDegreeFive g).trans (dif_neg (by decide : otherDegreeFive ≠ selectedDegreeFive))
  exact (congrArg f hp).trans (map_zero f)

end MO300462

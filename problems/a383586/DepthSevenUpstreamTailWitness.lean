import DepthSevenTupleCore

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth7UpstreamTailWitness :
    ¬ canEmptyWithin 7 (![16, 62, 291, 46864] : State) := by
  intro reached
  have accepted := (canEmptyFour_spec 7 16 62 291 46864).trans ((canEmptyCheckFast_spec _ _).mpr reached)
  have rejected : canEmptyFour 7 16 62 291 46864 = false := by decide +kernel
  rw [rejected] at accepted
  contradiction

end OMA.S_oeis_a383586

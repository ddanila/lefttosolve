namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth4UpstreamTailWitness :
    ¬ canEmptyWithin 4 (![5, 13, 19, 556] : State) := by
  intro reached
  have accepted := (canEmptyFour_spec 4 5 13 19 556).trans ((canEmptyCheckFast_spec _ _).mpr reached)
  have rejected : canEmptyFour 4 5 13 19 556 = false := by decide +kernel
  rw [rejected] at accepted
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth5UpstreamTailWitness :
    ¬ canEmptyWithin 5 (![13, 23, 27, 1954] : State) := by
  intro reached
  have accepted := (canEmptyFour_spec 5 13 23 27 1954).trans ((canEmptyCheckFast_spec _ _).mpr reached)
  have rejected : canEmptyFour 5 13 23 27 1954 = false := by decide +kernel
  rw [rejected] at accepted
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth6UpstreamTailWitness :
    ¬ canEmptyWithin 6 (![27, 46, 53, 7939] : State) := by
  intro reached
  have accepted := (canEmptyFour_spec 6 27 46 53 7939).trans ((canEmptyCheckFast_spec _ _).mpr reached)
  have rejected : canEmptyFour 6 27 46 53 7939 = false := by decide +kernel
  rw [rejected] at accepted
  contradiction

end OMA.S_oeis_a383586

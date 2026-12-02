namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightGapWitness : ¬ diameterAtMost 29984 8 := by
  intro upper
  have reached := upper ![23, 886, 948, 28127] (by decide)
  have rejected : canEmptyFour 8 23 886 948 28127 = false := by decide +kernel
  have accepted := (canEmptyCheckFast_spec 8 _).mpr reached
  rw [← canEmptyFour_spec, rejected] at accepted
  contradiction

#print axioms depthEightGapWitness

end OMA.S_oeis_a383586

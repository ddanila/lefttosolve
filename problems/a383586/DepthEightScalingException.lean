namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction22843 : ¬ diameterAtMost 22843 8 :=
  depthEightTupleObstruction 22843 344 380 911 21208 (by decide) (by decide +kernel)

#print axioms depthEightObstruction22843

end OMA.S_oeis_a383586

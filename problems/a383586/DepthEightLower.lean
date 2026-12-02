namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightLower : ¬ diameterAtMost 2876 7 :=
  tupleObstruction 2876 1 128 290 2457 (by decide) (by decide +kernel)

#print axioms depthEightLower

end OMA.S_oeis_a383586

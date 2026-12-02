namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch0 : tailTripleCheck 7 64 100 485 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch1 : tailTripleCheck 7 64 132 453 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch2 : tailTripleCheck 7 64 132 485 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch3 : tailTripleCheck 7 32 264 353 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch4 : tailTripleCheck 7 32 264 485 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch5 : tailTripleCheck 7 32 132 970 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

theorem depthEightUpstreamTailFast :
    ¬ canEmptyWithin 8 (![32, 132, 485, 165496] : State) := by
  have checked : tailTripleCheck 8 32 132 485 = true := by
    rw [tailTripleCheck]
    simp [eightFastBranch0, eightFastBranch1, eightFastBranch2,
      eightFastBranch3, eightFastBranch4, eightFastBranch5]
  apply auxiliarySafe_blocks 3 8 485 _ _ _ (tailTripleCheck_sound 8 32 132 485 165496 checked)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

end OMA.S_oeis_a383586

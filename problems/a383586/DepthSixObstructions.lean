namespace OMA.S_oeis_a383586

def depthSixVerifiedTotals : List ℕ := [551, 564, 573, 576, 594, 608]

private theorem depthSixObstructionOfCheck (n : ℕ) (state : State) (sum : total state = n)
    (rejected : canEmptyCheckFast 6 state = false) : ¬ diameterAtMost n 6 := by
  intro upper
  have reached := (canEmptyCheckFast_spec 6 state).mpr (upper state sum)
  rw [rejected] at reached
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthSixVerifiedTotals_obstruct (n : ℕ) (member : n ∈ depthSixVerifiedTotals) :
    ¬ diameterAtMost n 6 := by
  simp only [depthSixVerifiedTotals, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact depthSixObstructionOfCheck 551 ![93, 103, 127, 228]
      (by decide) (by decide +kernel)
  · exact depthSixObstructionOfCheck 564 ![87, 137, 167, 173]
      (by decide) (by decide +kernel)
  · exact depthSixObstructionOfCheck 573 ![94, 103, 164, 212]
      (by decide) (by decide +kernel)
  · exact depthSixObstructionOfCheck 576 ![89, 97, 111, 279]
      (by decide) (by decide +kernel)
  · exact depthSix594_direct
  · exact depthSixObstructionOfCheck 608 ![87, 103, 202, 216]
      (by decide) (by decide +kernel)

theorem depthSixVerifiedMultiples_obstruct (S : ℕ) (positive : 0 < S)
    (divisor : ∃ n ∈ depthSixVerifiedTotals, n ∣ S) : ¬ diameterAtMost S 6 := by
  obtain ⟨n, member, factor, rfl⟩ := divisor
  have factorPositive : 0 < factor := by
    by_contra h
    have hz : factor = 0 := by omega
    simp [hz] at positive
  simpa only [Nat.mul_comm] using
    not_diameterAtMost_scale n 6 factor factorPositive (depthSixVerifiedTotals_obstruct n member)

end OMA.S_oeis_a383586

import DirectFamilyCore

namespace OMA.S_oeis_a383586

private def assigned0 : List ℕ := [510, 623, 681, 718]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned0_checked : assigned0.all (directFamilyCheck 6 depthSixFamily6) = true :=
  by decide +kernel

private def assigned1 : List ℕ := [732, 736, 783]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned1_checked : assigned1.all (directFamilyCheck 6 depthSixFamily6) = true :=
  by decide +kernel

private def assignedTotals : List ℕ := assigned0 ++ assigned1

theorem depthSixFamilyObstruction6 : depthSixFamilyValid depthSixFamily6 := by
  apply directFamilyValid _ assignedTotals
  · decide +kernel
  · simp only [assignedTotals, List.all_append, Bool.and_true, assigned0_checked, assigned1_checked]

end OMA.S_oeis_a383586

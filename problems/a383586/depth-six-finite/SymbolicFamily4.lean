import DirectFamilyCore

namespace OMA.S_oeis_a383586

private def assigned0 : List ℕ := [488, 735, 746, 751]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned0_checked : assigned0.all (directFamilyCheck 6 depthSixFamily4) = true :=
  by decide +kernel

private def assigned1 : List ℕ := [757, 763, 784, 807]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned1_checked : assigned1.all (directFamilyCheck 6 depthSixFamily4) = true :=
  by decide +kernel

private def assigned2 : List ℕ := [1181]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned2_checked : assigned2.all (directFamilyCheck 6 depthSixFamily4) = true :=
  by decide +kernel

private def assignedTotals : List ℕ := assigned0 ++ assigned1 ++ assigned2

theorem depthSixFamilyObstruction4 : depthSixFamilyValid depthSixFamily4 := by
  apply directFamilyValid _ assignedTotals
  · decide +kernel
  · simp only [assignedTotals, List.all_append, Bool.and_true, assigned0_checked, assigned1_checked, assigned2_checked]

end OMA.S_oeis_a383586

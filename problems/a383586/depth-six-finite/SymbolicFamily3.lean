import DirectFamilyCore

namespace OMA.S_oeis_a383586

private def assigned0 : List ℕ := [490, 565, 575, 597]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned0_checked : assigned0.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assigned1 : List ℕ := [606, 615, 624, 636]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned1_checked : assigned1.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assigned2 : List ℕ := [637, 651, 654, 669]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned2_checked : assigned2.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assigned3 : List ℕ := [672, 682, 689, 690]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned3_checked : assigned3.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assigned4 : List ℕ := [691, 694, 699, 709]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned4_checked : assigned4.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assigned5 : List ℕ := [710, 721, 743, 749]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned5_checked : assigned5.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assigned6 : List ℕ := [761, 851, 883, 1317]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned6_checked : assigned6.all (directFamilyCheck 6 depthSixFamily3) = true :=
  by decide +kernel

private def assignedTotals : List ℕ := assigned0 ++ assigned1 ++ assigned2 ++ assigned3 ++ assigned4 ++ assigned5 ++ assigned6

theorem depthSixFamilyObstruction3 : depthSixFamilyValid depthSixFamily3 := by
  apply directFamilyValid _ assignedTotals
  · decide +kernel
  · simp only [assignedTotals, List.all_append, Bool.and_true, assigned0_checked, assigned1_checked, assigned2_checked, assigned3_checked, assigned4_checked, assigned5_checked, assigned6_checked]

end OMA.S_oeis_a383586

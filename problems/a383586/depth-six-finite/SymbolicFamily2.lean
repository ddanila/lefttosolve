import DirectFamilyCore

namespace OMA.S_oeis_a383586

private def assigned0 : List ℕ := [485, 489, 494, 522]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned0_checked : assigned0.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned1 : List ℕ := [545, 571, 607, 641]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned1_checked : assigned1.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned2 : List ℕ := [660, 692, 707, 715]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned2_checked : assigned2.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned3 : List ℕ := [725, 738, 741, 744]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned3_checked : assigned3.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned4 : List ℕ := [748, 762, 766, 770]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned4_checked : assigned4.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned5 : List ℕ := [779, 789, 816, 843]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned5_checked : assigned5.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned6 : List ℕ := [849, 868, 880, 892]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned6_checked : assigned6.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned7 : List ℕ := [894, 898, 900, 902]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned7_checked : assigned7.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned8 : List ℕ := [914, 917, 928, 929]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned8_checked : assigned8.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assigned9 : List ℕ := [1363, 1723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned9_checked : assigned9.all (directFamilyCheck 6 depthSixFamily2) = true :=
  by decide +kernel

private def assignedTotals : List ℕ := assigned0 ++ assigned1 ++ assigned2 ++ assigned3 ++ assigned4 ++ assigned5 ++ assigned6 ++ assigned7 ++ assigned8 ++ assigned9

theorem depthSixFamilyObstruction2 : depthSixFamilyValid depthSixFamily2 := by
  apply directFamilyValid _ assignedTotals
  · decide +kernel
  · simp only [assignedTotals, List.all_append, Bool.and_true, assigned0_checked, assigned1_checked, assigned2_checked, assigned3_checked, assigned4_checked, assigned5_checked, assigned6_checked, assigned7_checked, assigned8_checked, assigned9_checked]

end OMA.S_oeis_a383586

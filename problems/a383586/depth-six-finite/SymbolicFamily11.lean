import DirectFamilyCore

namespace OMA.S_oeis_a383586

private def assigned0 : List ℕ := [513, 581, 609, 657]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem assigned0_checked : assigned0.all (directFamilyCheck 6 depthSixFamily11) = true :=
  by decide +kernel

private def assignedTotals : List ℕ := assigned0

theorem depthSixFamilyObstruction11 : depthSixFamilyValid depthSixFamily11 := by
  apply directFamilyValid _ assignedTotals
  · decide +kernel
  · simp only [assignedTotals, assigned0_checked]

end OMA.S_oeis_a383586

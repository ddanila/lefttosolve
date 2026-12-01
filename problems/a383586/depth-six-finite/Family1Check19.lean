import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group19 : List ℕ := [1013, 1019, 1059, 1079]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group19_checked :
    family1Group19.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

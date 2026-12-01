import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group23 : List ℕ := [1631, 1769]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group23_checked :
    family1Group23.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

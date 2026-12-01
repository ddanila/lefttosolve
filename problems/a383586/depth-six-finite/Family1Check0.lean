import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group0 : List ℕ := [498, 505, 512, 515]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group0_checked :
    family1Group0.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group8 : List ℕ := [833, 837, 840, 842]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group8_checked :
    family1Group8.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

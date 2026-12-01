import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group18 : List ℕ := [967, 975, 989, 1009]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group18_checked :
    family1Group18.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

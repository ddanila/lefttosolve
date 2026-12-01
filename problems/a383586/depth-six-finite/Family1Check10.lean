import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group10 : List ℕ := [861, 864, 865, 867]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group10_checked :
    family1Group10.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

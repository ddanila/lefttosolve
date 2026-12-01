import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group5 : List ℕ := [794, 796, 797, 803]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group5_checked :
    family1Group5.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

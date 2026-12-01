import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group1 : List ℕ := [526, 539, 568, 577]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group1_checked :
    family1Group1.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

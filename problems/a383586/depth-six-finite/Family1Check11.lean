import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group11 : List ℕ := [869, 870, 875, 879]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group11_checked :
    family1Group11.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group13 : List ℕ := [895, 896, 897, 906]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group13_checked :
    family1Group13.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group3 : List ℕ := [773, 776, 777, 778]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group3_checked :
    family1Group3.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

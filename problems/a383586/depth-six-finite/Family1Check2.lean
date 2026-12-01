import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group2 : List ℕ := [616, 635, 754, 756]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group2_checked :
    family1Group2.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

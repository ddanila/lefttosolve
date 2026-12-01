import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group21 : List ℕ := [1447, 1457, 1471, 1499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group21_checked :
    family1Group21.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

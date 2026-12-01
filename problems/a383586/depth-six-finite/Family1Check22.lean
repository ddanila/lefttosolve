import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group22 : List ℕ := [1513, 1525, 1559, 1579]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group22_checked :
    family1Group22.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

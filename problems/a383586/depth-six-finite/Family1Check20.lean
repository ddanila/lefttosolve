import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group20 : List ℕ := [1101, 1147, 1393, 1401]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group20_checked :
    family1Group20.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

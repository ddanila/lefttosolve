import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group4 : List ℕ := [786, 788, 790, 791]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group4_checked :
    family1Group4.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

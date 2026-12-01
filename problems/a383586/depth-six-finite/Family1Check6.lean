import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group6 : List ℕ := [804, 805, 810, 811]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group6_checked :
    family1Group6.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

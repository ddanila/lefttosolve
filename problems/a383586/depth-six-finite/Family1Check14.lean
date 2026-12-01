import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group14 : List ℕ := [909, 910, 912, 921]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group14_checked :
    family1Group14.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

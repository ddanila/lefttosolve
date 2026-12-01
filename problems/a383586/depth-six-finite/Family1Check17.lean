import DirectFamilyCore
namespace OMA.S_oeis_a383586

def family1Group17 : List ℕ := [949, 953, 955, 963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem family1Group17_checked :
    family1Group17.all (directFamilyCheck 6 depthSixFamily1) = true := by decide +kernel

end OMA.S_oeis_a383586

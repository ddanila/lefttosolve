import DepthEightFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightRootChecked1 :
    (eightLookup1 3015).any (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1) = true := by decide +kernel

end OMA.S_oeis_a383586

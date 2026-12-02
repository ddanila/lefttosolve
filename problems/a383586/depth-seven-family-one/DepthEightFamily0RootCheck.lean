import DepthEightFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightRootChecked0 :
    (eightLookup0 3208).any (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0) = true := by decide +kernel

end OMA.S_oeis_a383586

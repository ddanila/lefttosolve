import DepthEightLowFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowRootChecked1 :
    (eightLowLookup1 3849).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1) = true := by decide +kernel

end OMA.S_oeis_a383586

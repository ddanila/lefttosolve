import DepthEightLowFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowRootChecked2 :
    (eightLowLookup2 3610).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2) = true := by decide +kernel

end OMA.S_oeis_a383586

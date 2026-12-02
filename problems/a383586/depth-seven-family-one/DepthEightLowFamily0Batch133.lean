import DepthEightLowFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked4256 :
    (List.range' 4256 3).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

end OMA.S_oeis_a383586

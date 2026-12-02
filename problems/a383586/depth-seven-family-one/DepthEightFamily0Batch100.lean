import DepthEightFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked3200 :
    (List.range' 3200 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked3204 :
    (List.range' 3204 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked3208 :
    (List.range' 3208 1).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

end OMA.S_oeis_a383586

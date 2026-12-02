import DepthEightLowFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked0 :
    (List.range' 0 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked4 :
    (List.range' 4 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked8 :
    (List.range' 8 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked12 :
    (List.range' 12 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked16 :
    (List.range' 16 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked20 :
    (List.range' 20 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked24 :
    (List.range' 24 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily0Checked28 :
    (List.range' 28 4).all (fun i => (eightLowLookup0 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)) = true := by decide +kernel

end OMA.S_oeis_a383586

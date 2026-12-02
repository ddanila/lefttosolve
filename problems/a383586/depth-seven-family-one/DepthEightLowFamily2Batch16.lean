import DepthEightLowFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked512 :
    (List.range' 512 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked516 :
    (List.range' 516 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked520 :
    (List.range' 520 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked524 :
    (List.range' 524 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked528 :
    (List.range' 528 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked532 :
    (List.range' 532 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked536 :
    (List.range' 536 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked540 :
    (List.range' 540 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

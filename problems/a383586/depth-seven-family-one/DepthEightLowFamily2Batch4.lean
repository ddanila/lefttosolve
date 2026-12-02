import DepthEightLowFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked128 :
    (List.range' 128 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked132 :
    (List.range' 132 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked136 :
    (List.range' 136 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked140 :
    (List.range' 140 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked144 :
    (List.range' 144 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked148 :
    (List.range' 148 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked152 :
    (List.range' 152 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked156 :
    (List.range' 156 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

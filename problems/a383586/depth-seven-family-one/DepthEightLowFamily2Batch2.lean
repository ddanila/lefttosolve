import DepthEightLowFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked64 :
    (List.range' 64 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked68 :
    (List.range' 68 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked72 :
    (List.range' 72 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked76 :
    (List.range' 76 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked80 :
    (List.range' 80 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked84 :
    (List.range' 84 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked88 :
    (List.range' 88 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked92 :
    (List.range' 92 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

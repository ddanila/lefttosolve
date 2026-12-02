import DepthEightLowFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2016 :
    (List.range' 2016 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2020 :
    (List.range' 2020 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2024 :
    (List.range' 2024 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2028 :
    (List.range' 2028 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2032 :
    (List.range' 2032 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2036 :
    (List.range' 2036 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2040 :
    (List.range' 2040 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily2Checked2044 :
    (List.range' 2044 4).all (fun i => (eightLowLookup2 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

import DepthEightLowFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked0 :
    (List.range' 0 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked4 :
    (List.range' 4 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked8 :
    (List.range' 8 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked12 :
    (List.range' 12 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked16 :
    (List.range' 16 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked20 :
    (List.range' 20 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked24 :
    (List.range' 24 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked28 :
    (List.range' 28 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

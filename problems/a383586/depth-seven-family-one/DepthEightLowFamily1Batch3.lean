import DepthEightLowFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked96 :
    (List.range' 96 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked100 :
    (List.range' 100 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked104 :
    (List.range' 104 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked108 :
    (List.range' 108 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked112 :
    (List.range' 112 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked116 :
    (List.range' 116 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked120 :
    (List.range' 120 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked124 :
    (List.range' 124 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

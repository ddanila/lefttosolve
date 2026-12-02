import DepthEightLowFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked32 :
    (List.range' 32 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked36 :
    (List.range' 36 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked40 :
    (List.range' 40 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked44 :
    (List.range' 44 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked48 :
    (List.range' 48 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked52 :
    (List.range' 52 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked56 :
    (List.range' 56 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightLowFamily1Checked60 :
    (List.range' 60 4).all (fun i => (eightLowLookup1 i).any
      (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

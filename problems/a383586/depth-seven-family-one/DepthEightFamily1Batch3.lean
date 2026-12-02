import DepthEightFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked96 :
    (List.range' 96 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked100 :
    (List.range' 100 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked104 :
    (List.range' 104 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked108 :
    (List.range' 108 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked112 :
    (List.range' 112 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked116 :
    (List.range' 116 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked120 :
    (List.range' 120 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked124 :
    (List.range' 124 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

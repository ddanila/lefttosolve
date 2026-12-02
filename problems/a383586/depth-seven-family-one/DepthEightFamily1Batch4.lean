import DepthEightFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked128 :
    (List.range' 128 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked132 :
    (List.range' 132 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked136 :
    (List.range' 136 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked140 :
    (List.range' 140 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked144 :
    (List.range' 144 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked148 :
    (List.range' 148 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked152 :
    (List.range' 152 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked156 :
    (List.range' 156 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

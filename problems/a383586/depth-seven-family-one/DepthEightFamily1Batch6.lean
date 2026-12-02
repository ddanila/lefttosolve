import DepthEightFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked192 :
    (List.range' 192 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked196 :
    (List.range' 196 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked200 :
    (List.range' 200 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked204 :
    (List.range' 204 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked208 :
    (List.range' 208 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked212 :
    (List.range' 212 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked216 :
    (List.range' 216 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked220 :
    (List.range' 220 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

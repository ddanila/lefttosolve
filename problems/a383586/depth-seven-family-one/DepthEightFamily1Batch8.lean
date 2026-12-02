import DepthEightFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked256 :
    (List.range' 256 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked260 :
    (List.range' 260 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked264 :
    (List.range' 264 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked268 :
    (List.range' 268 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked272 :
    (List.range' 272 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked276 :
    (List.range' 276 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked280 :
    (List.range' 280 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked284 :
    (List.range' 284 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

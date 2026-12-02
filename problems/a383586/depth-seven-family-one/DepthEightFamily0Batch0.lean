import DepthEightFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked0 :
    (List.range' 0 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked4 :
    (List.range' 4 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked8 :
    (List.range' 8 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked12 :
    (List.range' 12 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked16 :
    (List.range' 16 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked20 :
    (List.range' 20 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked24 :
    (List.range' 24 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily0Checked28 :
    (List.range' 28 4).all (fun i => (eightLookup0 i).any
      (sevenMemoNodeCheck 165319 eightTarget0 eightLookup0)) = true := by decide +kernel

end OMA.S_oeis_a383586

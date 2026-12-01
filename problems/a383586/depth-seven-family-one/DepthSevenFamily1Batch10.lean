import DepthSevenFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked320 :
    (List.range' 320 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked324 :
    (List.range' 324 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked328 :
    (List.range' 328 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked332 :
    (List.range' 332 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked336 :
    (List.range' 336 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked340 :
    (List.range' 340 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked344 :
    (List.range' 344 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked348 :
    (List.range' 348 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

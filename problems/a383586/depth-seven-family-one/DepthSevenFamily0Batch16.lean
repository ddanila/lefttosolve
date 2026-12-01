import DepthSevenFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked512 :
    (List.range' 512 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked516 :
    (List.range' 516 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked520 :
    (List.range' 520 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked524 :
    (List.range' 524 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked528 :
    (List.range' 528 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked532 :
    (List.range' 532 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked536 :
    (List.range' 536 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked540 :
    (List.range' 540 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

end OMA.S_oeis_a383586

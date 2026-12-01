import DepthSevenFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked96 :
    (List.range' 96 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked100 :
    (List.range' 100 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked104 :
    (List.range' 104 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked108 :
    (List.range' 108 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked112 :
    (List.range' 112 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked116 :
    (List.range' 116 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked120 :
    (List.range' 120 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked124 :
    (List.range' 124 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

end OMA.S_oeis_a383586

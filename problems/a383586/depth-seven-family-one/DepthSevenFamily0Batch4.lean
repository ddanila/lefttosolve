import DepthSevenFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked128 :
    (List.range' 128 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked132 :
    (List.range' 132 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked136 :
    (List.range' 136 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked140 :
    (List.range' 140 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked144 :
    (List.range' 144 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked148 :
    (List.range' 148 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked152 :
    (List.range' 152 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked156 :
    (List.range' 156 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

end OMA.S_oeis_a383586

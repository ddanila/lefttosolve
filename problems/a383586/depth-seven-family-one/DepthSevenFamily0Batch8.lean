import DepthSevenFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked256 :
    (List.range' 256 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked260 :
    (List.range' 260 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked264 :
    (List.range' 264 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked268 :
    (List.range' 268 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked272 :
    (List.range' 272 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked276 :
    (List.range' 276 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked280 :
    (List.range' 280 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked284 :
    (List.range' 284 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

end OMA.S_oeis_a383586

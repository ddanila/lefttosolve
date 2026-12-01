import DepthSevenFamily0Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked32 :
    (List.range' 32 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked36 :
    (List.range' 36 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked40 :
    (List.range' 40 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked44 :
    (List.range' 44 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked48 :
    (List.range' 48 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked52 :
    (List.range' 52 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked56 :
    (List.range' 56 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenChecked60 :
    (List.range' 60 4).all (fun i => (sevenLookup i).any
      (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)) = true := by decide +kernel

end OMA.S_oeis_a383586

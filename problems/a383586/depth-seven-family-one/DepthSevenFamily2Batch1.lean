import DepthSevenFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked32 :
    (List.range' 32 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked36 :
    (List.range' 36 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked40 :
    (List.range' 40 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked44 :
    (List.range' 44 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked48 :
    (List.range' 48 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked52 :
    (List.range' 52 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked56 :
    (List.range' 56 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked60 :
    (List.range' 60 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

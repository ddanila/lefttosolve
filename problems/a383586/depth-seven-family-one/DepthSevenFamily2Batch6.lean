import DepthSevenFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked192 :
    (List.range' 192 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked196 :
    (List.range' 196 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked200 :
    (List.range' 200 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked204 :
    (List.range' 204 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked208 :
    (List.range' 208 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked212 :
    (List.range' 212 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked216 :
    (List.range' 216 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked220 :
    (List.range' 220 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

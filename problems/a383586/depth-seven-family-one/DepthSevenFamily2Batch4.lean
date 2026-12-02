import DepthSevenFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked128 :
    (List.range' 128 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked132 :
    (List.range' 132 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked136 :
    (List.range' 136 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked140 :
    (List.range' 140 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked144 :
    (List.range' 144 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked148 :
    (List.range' 148 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked152 :
    (List.range' 152 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked156 :
    (List.range' 156 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

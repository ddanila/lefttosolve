import DepthSevenFamily2Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked96 :
    (List.range' 96 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked100 :
    (List.range' 100 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked104 :
    (List.range' 104 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked108 :
    (List.range' 108 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked112 :
    (List.range' 112 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked116 :
    (List.range' 116 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked120 :
    (List.range' 120 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily2Checked124 :
    (List.range' 124 4).all (fun i => (sevenLookup2 i).any
      (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)) = true := by decide +kernel

end OMA.S_oeis_a383586

import DepthSevenFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked160 :
    (List.range' 160 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked164 :
    (List.range' 164 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked168 :
    (List.range' 168 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked172 :
    (List.range' 172 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked176 :
    (List.range' 176 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked180 :
    (List.range' 180 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked184 :
    (List.range' 184 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked188 :
    (List.range' 188 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

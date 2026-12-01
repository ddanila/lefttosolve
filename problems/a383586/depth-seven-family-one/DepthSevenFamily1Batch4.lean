import DepthSevenFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked128 :
    (List.range' 128 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked132 :
    (List.range' 132 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked136 :
    (List.range' 136 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked140 :
    (List.range' 140 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked144 :
    (List.range' 144 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked148 :
    (List.range' 148 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked152 :
    (List.range' 152 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked156 :
    (List.range' 156 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

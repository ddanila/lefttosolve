import DepthSevenFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked96 :
    (List.range' 96 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked100 :
    (List.range' 100 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked104 :
    (List.range' 104 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked108 :
    (List.range' 108 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked112 :
    (List.range' 112 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked116 :
    (List.range' 116 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked120 :
    (List.range' 120 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sevenFamily1Checked124 :
    (List.range' 124 4).all (fun i => (sevenLookup1 i).any
      (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586

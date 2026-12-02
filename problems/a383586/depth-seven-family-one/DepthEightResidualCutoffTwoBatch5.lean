import DepthEightResidualCutoffTwoData

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked160 : (List.range' 160 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked164 : (List.range' 164 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked168 : (List.range' 168 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked172 : (List.range' 172 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked176 : (List.range' 176 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked180 : (List.range' 180 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked184 : (List.range' 184 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked188 : (List.range' 188 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

end OMA.S_oeis_a383586

import DepthEightResidualCutoffTwoData

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked32 : (List.range' 32 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked36 : (List.range' 36 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked40 : (List.range' 40 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked44 : (List.range' 44 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked48 : (List.range' 48 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked52 : (List.range' 52 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked56 : (List.range' 56 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked60 : (List.range' 60 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

end OMA.S_oeis_a383586

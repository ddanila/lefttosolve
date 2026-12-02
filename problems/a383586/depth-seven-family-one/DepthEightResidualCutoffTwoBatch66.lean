import DepthEightResidualCutoffTwoData

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2112 : (List.range' 2112 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2116 : (List.range' 2116 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2120 : (List.range' 2120 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2124 : (List.range' 2124 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2128 : (List.range' 2128 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2132 : (List.range' 2132 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2136 : (List.range' 2136 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2140 : (List.range' 2140 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

end OMA.S_oeis_a383586

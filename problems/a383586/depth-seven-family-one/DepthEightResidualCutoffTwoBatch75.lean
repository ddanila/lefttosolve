import DepthEightResidualCutoffTwoData

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2400 : (List.range' 2400 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2404 : (List.range' 2404 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2408 : (List.range' 2408 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2412 : (List.range' 2412 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2416 : (List.range' 2416 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2420 : (List.range' 2420 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2424 : (List.range' 2424 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked2428 : (List.range' 2428 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

end OMA.S_oeis_a383586

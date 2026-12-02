import DepthEightResidualCutoffTwoData

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked768 : (List.range' 768 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked772 : (List.range' 772 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked776 : (List.range' 776 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked780 : (List.range' 780 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked784 : (List.range' 784 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked788 : (List.range' 788 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked792 : (List.range' 792 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem residualCutoffTwoChecked796 : (List.range' 796 4).all (fun index =>
    (probeLookup index).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)) = true := by
  decide +kernel

end OMA.S_oeis_a383586

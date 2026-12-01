import Boundary29To30
import Boundary31To32
import Boundary33To34
import Boundary35To36
import Boundary37To38
import Boundary39To40
import Boundary41To42
import Boundary43To44
import Boundary45To46

namespace OMA.S_oeis_a383586

theorem depth472Range29_46_covered : boundaryRowsCovered 472 6 29 46 := by
  intro a b lo hi row index
  by_cases cut30 : a ≤ 30
  · exact depth472Range29_30_covered a b (by omega) cut30 row index
  by_cases cut32 : a ≤ 32
  · exact depth472Range31_32_covered a b (by omega) cut32 row index
  by_cases cut34 : a ≤ 34
  · exact depth472Range33_34_covered a b (by omega) cut34 row index
  by_cases cut36 : a ≤ 36
  · exact depth472Range35_36_covered a b (by omega) cut36 row index
  by_cases cut38 : a ≤ 38
  · exact depth472Range37_38_covered a b (by omega) cut38 row index
  by_cases cut40 : a ≤ 40
  · exact depth472Range39_40_covered a b (by omega) cut40 row index
  by_cases cut42 : a ≤ 42
  · exact depth472Range41_42_covered a b (by omega) cut42 row index
  by_cases cut44 : a ≤ 44
  · exact depth472Range43_44_covered a b (by omega) cut44 row index
  exact depth472Range45_46_covered a b (by omega) hi row index

end OMA.S_oeis_a383586

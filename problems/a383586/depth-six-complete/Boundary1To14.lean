import Boundary1To2
import Boundary3To4
import Boundary5To6
import Boundary7To7
import Boundary8To8
import Boundary9To9
import Boundary10To10
import Boundary11To11
import Boundary12To12
import Boundary13To13
import Boundary14To14

namespace OMA.S_oeis_a383586

theorem depth472Range1_14_covered : boundaryRowsCovered 472 6 1 14 := by
  intro a b lo hi row index
  by_cases cut2 : a ≤ 2
  · exact depth472Range1_2_covered a b (by omega) cut2 row index
  by_cases cut4 : a ≤ 4
  · exact depth472Range3_4_covered a b (by omega) cut4 row index
  by_cases cut6 : a ≤ 6
  · exact depth472Range5_6_covered a b (by omega) cut6 row index
  by_cases cut7 : a ≤ 7
  · exact depth472Range7_7_covered a b (by omega) cut7 row index
  by_cases cut8 : a ≤ 8
  · exact depth472Range8_8_covered a b (by omega) cut8 row index
  by_cases cut9 : a ≤ 9
  · exact depth472Range9_9_covered a b (by omega) cut9 row index
  by_cases cut10 : a ≤ 10
  · exact depth472Range10_10_covered a b (by omega) cut10 row index
  by_cases cut11 : a ≤ 11
  · exact depth472Range11_11_covered a b (by omega) cut11 row index
  by_cases cut12 : a ≤ 12
  · exact depth472Range12_12_covered a b (by omega) cut12 row index
  by_cases cut13 : a ≤ 13
  · exact depth472Range13_13_covered a b (by omega) cut13 row index
  exact depth472Range14_14_covered a b (by omega) hi row index

end OMA.S_oeis_a383586

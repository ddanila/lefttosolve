import Boundary47To49
import Boundary50To52
import Boundary53To56
import Boundary57To61
import Boundary62To66
import Boundary67To72
import Boundary73To81
import Boundary82To104
import Boundary105To118


namespace OMA.S_oeis_a383586

theorem depth472Range47_118_covered : boundaryRowsCovered 472 6 47 118 := by
  intro a b lo hi row index
  by_cases cut49 : a ≤ 49
  · exact depth472Range47_49_covered a b (by omega) cut49 row index
  by_cases cut52 : a ≤ 52
  · exact depth472Range50_52_covered a b (by omega) cut52 row index
  by_cases cut56 : a ≤ 56
  · exact depth472Range53_56_covered a b (by omega) cut56 row index
  by_cases cut61 : a ≤ 61
  · exact depth472Range57_61_covered a b (by omega) cut61 row index
  by_cases cut66 : a ≤ 66
  · exact depth472Range62_66_covered a b (by omega) cut66 row index
  by_cases cut72 : a ≤ 72
  · exact depth472Range67_72_covered a b (by omega) cut72 row index
  by_cases cut81 : a ≤ 81
  · exact depth472Range73_81_covered a b (by omega) cut81 row index
  by_cases cut104 : a ≤ 104
  · exact depth472Range82_104_covered a b (by omega) cut104 row index
  exact depth472Range105_118_covered a b (by omega) hi row index

end OMA.S_oeis_a383586

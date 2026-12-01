import BoundaryFirst15
import BoundaryFirst16
import BoundaryFirst17
import BoundaryFirst18
import BoundaryFirst19
import BoundaryFirst20
import BoundaryFirst21
import BoundaryFirst22
import BoundaryFirst23
import BoundaryFirst24
import BoundaryFirst25
import BoundaryFirst26
import BoundaryFirst27
import BoundaryFirst28


namespace OMA.S_oeis_a383586

theorem depth472Range15_28_covered : boundaryRowsCovered 472 6 15 28 := by
  intro a b lo hi row index
  interval_cases a
  · exact depth472Range15_15_covered 15 b (by decide) (by decide) row index
  · exact depth472Range16_16_covered 16 b (by decide) (by decide) row index
  · exact depth472Range17_17_covered 17 b (by decide) (by decide) row index
  · exact depth472Range18_18_covered 18 b (by decide) (by decide) row index
  · exact depth472Range19_19_covered 19 b (by decide) (by decide) row index
  · exact depth472Range20_20_covered 20 b (by decide) (by decide) row index
  · exact depth472Range21_21_covered 21 b (by decide) (by decide) row index
  · exact depth472Range22_22_covered 22 b (by decide) (by decide) row index
  · exact depth472Range23_23_covered 23 b (by decide) (by decide) row index
  · exact depth472Range24_24_covered 24 b (by decide) (by decide) row index
  · exact depth472Range25_25_covered 25 b (by decide) (by decide) row index
  · exact depth472Range26_26_covered 26 b (by decide) (by decide) row index
  · exact depth472Range27_27_covered 27 b (by decide) (by decide) row index
  · exact depth472Range28_28_covered 28 b (by decide) (by decide) row index

end OMA.S_oeis_a383586

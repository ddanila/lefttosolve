import Boundary1To14
import Boundary15To28
import Boundary29To46
import Boundary47To118
import SymbolicAllCheckpoint
import DepthSixParts

namespace OMA.S_oeis_a383586

theorem lastDiameter_six :
    hasDiameter 472 6 ∧ ∀ S : ℕ, 472 < S → ¬ hasDiameter S 6 :=
  lastDiameter_six_of_parts
    (depthSixUpper_of_ranges depth472Range1_14_covered depth472Range15_28_covered
      depth472Range29_46_covered depth472Range47_118_covered)
    depthSixFiniteObstructions_verified

#print axioms lastDiameter_six

end OMA.S_oeis_a383586

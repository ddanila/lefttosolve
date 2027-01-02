import Threshold
namespace PairDigits
open SmoothJumps

def missed := (2:ℕ)^index 11021 ||| (2:ℕ)^index 11024

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem verified :
    (shifted 107 &&& query) = clear query missed ∧
    (shifted 869 &&& query) = 2^index 19635 ∧
    digit (2^17) square (2*11021) = 106 ∧
    digit (2^17) square (2*11024) = 106 ∧
    digit (2^17) square (2*19635) = 870 := by
  decide +kernel

end PairDigits

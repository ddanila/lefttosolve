import OMAStatements.S_oeis_a330744

namespace A330744

open OMA.S_oeis_a330744

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leftRecord : [7, 4, 2, 1, 1, 1, 1, 1, 1] ∈ leftPrefix 1927522396800 := by
  decide +kernel

end A330744

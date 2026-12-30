import FormalConjectures.ErdosProblems.«789»
import DependencyClosure
import Lean

/-! Extract every local declaration used by the square-root question. -/

open Lean FormalConjecturesVerifier.Dependencies

run_cmd do
  let env ← getEnv
  let target := ``Erdos789.erdos_789.variants.sq
  let some owner := moduleOf? env target | throwError "target has no owner"
  let data ← closureJson env #[`FormalConjectures, `FormalConjecturesUtil] target owner
  IO.println data.compress

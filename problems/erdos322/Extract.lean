import FormalConjectures.ErdosProblems.«322»
import DependencyClosure
import Lean

/-! Extract every local declaration used by the power-sum question. -/

open Lean FormalConjecturesVerifier.Dependencies

run_cmd do
  let env ← getEnv
  let target := ``Erdos322.erdos_322
  let some owner := moduleOf? env target | throwError "target has no owner"
  let data ← closureJson env #[`FormalConjectures, `FormalConjecturesUtil] target owner
  IO.println data.compress

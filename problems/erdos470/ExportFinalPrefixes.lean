import FixedPrimeCertificates

open Erdos470Audit

/-- Export the active state list in enumeration order, including empty searches.
Each row contains factors, base, divisor sum, start prime, and candidate count. -/
def main : IO Unit := do
  let limit := 10 ^ 21
  let states := enumerateFinalPrefixes limit 3 (27 * 343 * 169) (40 * 400 * 183) 31
  for state in states do
    if state.active limit then
      let factors := String.intercalate "," <|
        state.factors.map fun (p, e) => s!"[{p},{e}]"
      IO.println s!"[[{factors}],{state.base},{state.baseSigma},{state.start},{state.candidates.length}]"

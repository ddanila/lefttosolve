import Engine

def main (args : List String) : IO Unit := do
  let some n := args.head?.bind String.toNat? | throw (IO.userError "expected a length")
  let xs := A381003.first n
  for i in [0:xs.length], d in xs do
    IO.println s!"{i} {d}"

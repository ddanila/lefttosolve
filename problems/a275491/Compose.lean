import Assembled
import Implication

/-!
The external result in transfer also follows from the merged proof
of Erdős 470(ii), assembled by @poyih in #398725. See ../a275494/README.md for credits.
-/

theorem WeirdBelowTen.replayed : type_of% @OMA.S_oeis_a275491.main :=
  WeirdBelowTen.transfer OMA.solution

#print axioms OMA.solution
#print axioms WeirdBelowTen.replayed

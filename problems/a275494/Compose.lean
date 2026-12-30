import Assembled
import Implication

/-!
The external result in exactStatement also follows from the merged proof
of Erdős 470(ii), assembled by @poyih in #398725. See README for credits.
-/

theorem WeirdComparison.replayed : type_of% @OMA.S_oeis_a275494.main :=
  WeirdComparison.exactStatement OMA.solution

#print axioms OMA.solution
#print axioms WeirdComparison.replayed

import Part1
import Part2
import Part3
import Part4
import Implication

/-!
Replay @PythonProgrammer77's four parts together with the two changes of
variables from PascalGap. The reduction and finite cases also credit
@yuka30240 and @UlteriorAI. Each part keeps the original proof and exposes
its final theorem under a distinct name to avoid an import collision.
-/

theorem PascalGap.composed : OMA.R_oeis_a062730_R3.H1 :=
  PascalGap.transfer (OMA.R_oeis_a062730_R2_H1_R2.main
    OMA.solutionH1 OMA.solutionH2 OMA.solutionH3 OMA.solutionH4)

#print axioms PascalGap.composed

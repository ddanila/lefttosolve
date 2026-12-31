import GirthTail
import ProofR3

/-!
The merged reduction and its accepted first step would give the
impossible girth tail if the second hypothesis held.
-/

namespace LargeGirth

theorem false_R3 (h : Counterexample) :
    ¬ OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3.H2 :=
  fun h₂ => tail_false h (OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3.main OMA.solution h₂)

#print axioms OMA.solution
#print axioms OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3.main
#print axioms false_R3

end LargeGirth

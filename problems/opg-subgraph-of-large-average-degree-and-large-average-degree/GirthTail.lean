import Implication
import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

/-!
Steiner and Sudakov's counterexample already obstructs the second
reduction, independently of the first reduction's empty-graph issue.
-/

namespace LargeGirth

theorem tail_false (h : Counterexample) :
    ¬ OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2.H2 := by
  obtain ⟨k, hk, bad⟩ := h
  intro proposed
  obtain ⟨d, works⟩ := proposed 6 k (by decide) hk
  obtain ⟨n, G, _, hd, blocks⟩ := bad d
  have hd' := (compare_averages _ _ _).mp hd
  obtain ⟨H, _, hh, hg⟩ := works (Fin n) G (by simpa only [Fintype.card_fin] using hd')
  rw [count_edges H] at hh
  have he := blocks H ((compare_averages _ _ _).mpr (by
    rw [Set.fintypeCard_eq_ncard]
    exact hh))
  exact (not_lt_of_ge he) (by simpa using hg)

#print axioms tail_false

end LargeGirth

/-
The type of Counterexample comes from Raphael Steiner and Benny Sudakov,
Challenge.lean, commit 3f7ce8419cacb142b19f620917fa1b3c0f61378e.
SPDX-License-Identifier: Apache-2.0
-/
import OMAStatements.S_opg_subgraph_of_large_average_degree_and_large_average_degree

/-!
Transfer the six-cycle obstruction to the real-valued Open Problem Garden
statement. The counterexample theorem is an explicit hypothesis.
-/

namespace LargeGirth
open SimpleGraph
open scoped Classical

def Counterexample : Prop :=
    ∃ k : ℕ, 0 < k ∧ ∀ d : ℕ, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      0 < n ∧ (d : ℚ) ≤ 2 * (G.edgeSet.ncard : ℚ) / n ∧
        ∀ H : G.Subgraph,
          (k : ℚ) ≤ 2 * (H.coe.edgeSet.ncard : ℚ) / Fintype.card ↥H.verts →
          H.coe.egirth ≤ 6

theorem count_edges {V : Type} {G : SimpleGraph V} (H : G.Subgraph) :
    H.edgeSet.ncard = H.coe.edgeSet.ncard := by
  rw [← Subgraph.image_coe_edgeSet_coe H]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

theorem compare_averages (d m n : ℕ) :
    (d : ℚ) ≤ 2 * (m : ℚ) / n ↔ (d : ℝ) ≤ 2 * (m : ℝ) / n := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem transfer (h : Counterexample) :
    ¬ (type_of% @OMA.S_opg_subgraph_of_large_average_degree_and_large_average_degree.main) := by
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

#print axioms count_edges
#print axioms compare_averages
#print axioms transfer

end LargeGirth

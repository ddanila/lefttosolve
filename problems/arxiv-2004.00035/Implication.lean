/-
The type of SixCycle comes from Raphael Steiner and Benny Sudakov,
Avoidability/Cycles.lean, commit 3f7ce8419cacb142b19f620917fa1b3c0f61378e.
SPDX-License-Identifier: Apache-2.0
-/
import OMAReductions.R_arxiv_2004_00035_R1

/-!
McCarty's Conjecture 4 fails already at girth seven.
The bipartite, square-free host theorem is an explicit input.
-/

namespace McCarty
open SimpleGraph OMA.S_arxiv_2004_00035
open scoped Classical

def SixCycle : Prop :=
    ∃ k : ℕ, ∀ d : ℕ, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      0 < n ∧ G.IsBipartite ∧ (cycleGraph 4).Free G ∧ d ≤ G.minDegree ∧
        ∀ H : G.Subgraph, Nonempty H.verts →
          (k : ℚ) ≤ 2 * (H.coe.edgeSet.ncard : ℚ) / Fintype.card ↥H.verts →
          cycleGraph 6 ⊑ H.coe

private def square (i : Fin 4) : Fin 2 ⊕ Fin 2 :=
  if i = 0 then .inl 0 else if i = 1 then .inr 0 else if i = 2 then .inl 1 else .inr 1

theorem has_square {t : ℕ} (ht : 2 ≤ t) :
    cycleGraph 4 ⊑ completeBipartiteGraph (Fin t) (Fin t) := by
  have sm : ∀ i j, (cycleGraph 4).Adj i j →
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (square i) (square j) := by
    simp only [completeBipartiteGraph_adj, cycleGraph_adj']
    decide
  have si : ∀ i j : Fin 4, square i = square j → i = j := by decide
  have a : cycleGraph 4 ⊑ completeBipartiteGraph (Fin 2) (Fin 2) :=
    ⟨⟨⟨square, fun {i j} => sm i j⟩, fun {i j} => si i j⟩⟩
  let f : Fin 2 → Fin t := Fin.castLE ht
  have hi : Function.Injective f := Fin.castLE_injective ht
  refine a.trans ⟨⟨⟨Sum.map f f, ?_⟩, Sum.map_injective.mpr ⟨hi, hi⟩⟩⟩
  rintro (i|i) (j|j) h <;> exact h

theorem degree_bound {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (G.minDegree : ℚ) ≤ avgDegree G := by
  have h : G.minDegree * n ≤ 2 * G.edgeSet.ncard := by
    calc
      _ = ∑ _v : Fin n, G.minDegree := by simp [mul_comm]
      _ ≤ ∑ v : Fin n, G.degree v :=
        Finset.sum_le_sum fun v _ => G.minDegree_le_degree v
      _ = _ := by
        rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [avgDegree, Nat.card_fin, le_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast h

theorem small_cycle {V : Type} (G : SimpleGraph V) (h : cycleGraph 6 ⊑ G) :
    G.egirth ≤ 6 := by
  obtain ⟨_, _, hc, hl⟩ := (cycleGraph_isContained_iff (by decide : 2 < 6)).mp h
  simpa only [hl, Nat.cast_ofNat] using hc.egirth_le_length

theorem tail_false (h : SixCycle) : ¬ OMA.R_arxiv_2004_00035_R1.H2 := by
  obtain ⟨m, hosts⟩ := h
  rintro ⟨f, works⟩
  let t := m + 2
  obtain ⟨n, G, hn, hb, h4, hd, h6⟩ := hosts (f t 7)
  have he : (f t 7 : ℚ) ≤ avgDegree G :=
    (Nat.cast_le.mpr hd).trans (degree_bound hn G)
  rcases works t 7 le_rfl (Fin n) G hb he with hc | ⟨s, ha, hg⟩
  · exact h4 ((has_square (show 2 ≤ t by omega)).trans hc)
  let H := (⊤ : G.Subgraph).induce s
  rw [induce_eq_coe_induce_top] at ha hg
  change (t : ℚ) ≤ avgDegree H.coe at ha
  change (7 : ℕ∞) ≤ H.coe.egirth at hg
  rw [avgDegree, Nat.card_eq_fintype_card] at ha
  have hn' : Nonempty H.verts := by
    by_contra hempty
    rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hempty),
      Nat.cast_zero, div_zero] at ha
    exact (not_le_of_gt (Nat.cast_pos.mpr (by omega : 0 < t))) ha
  have hc := h6 H hn' ((Nat.cast_le.mpr (by omega : m ≤ t)).trans ha)
  exact (by decide : ¬ (7 : ℕ∞) ≤ 6) (hg.trans (small_cycle H.coe hc))

theorem transfer (h : SixCycle) : ¬ (type_of% @OMA.S_arxiv_2004_00035.main) := by
  rintro ⟨f, works⟩
  exact tail_false h ⟨f, fun t k _ => works t k⟩

#print axioms has_square
#print axioms degree_bound
#print axioms small_cycle
#print axioms tail_false
#print axioms transfer

end McCarty

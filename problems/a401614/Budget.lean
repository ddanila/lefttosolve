import OMAStatements.S_oeis_a401614
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

open OMA.S_oeis_a401614

namespace A401614

private def visibility {n : ℕ} (h : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj := Sees h
  symm := ⟨by
    intro i j hij
    refine ⟨hij.1.symm, fun k hk => ?_⟩
    simpa only [abs_sub_comm (i : ℤ) j, abs_sub_comm (i : ℤ) k, abs_sub_comm (k : ℤ) j, add_comm] using hij.2 k (Or.comm.mp hk)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem path_le_visibility {n : ℕ} (h : Fin n → ℕ) :
    SimpleGraph.pathGraph n ≤ visibility h := by
  intro i j hij
  rw [SimpleGraph.pathGraph_adj] at hij
  refine ⟨?_, fun k hk => ?_⟩
  · intro heq
    subst j
    omega
  · change i.val < k.val ∧ k.val < j.val ∨ j.val < k.val ∧ k.val < i.val at hk
    omega

private theorem budget_eq_twice_edges {n : ℕ} {h : Fin n → ℕ} (hv : Valid h) :
    ∑ i, h i = 2 * Nat.card (visibility h).edgeSet := by
  classical
  let G := visibility h
  have hd (i : Fin n) : h i = G.degree i := by
    rw [← hv i, ← G.card_neighborSet_eq_degree]
    exact Nat.card_eq_fintype_card
  simp_rw [hd]
  rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- The visibility graph is connected and the budget counts edges twice. -/
theorem even_budget_and_lower_bound {n : ℕ} {h : Fin n → ℕ} (hv : Valid h) :
    Even (∑ i, h i) ∧ 2 * (n - 1) ≤ ∑ i, h i := by
  have he := budget_eq_twice_edges hv
  refine ⟨⟨Nat.card (visibility h).edgeSet, by omega⟩, ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    have hc := (SimpleGraph.pathGraph_connected n).mono (path_le_visibility h)
    have hb := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at hb
    change n + 1 ≤ Nat.card (visibility h).edgeSet + 1 at hb
    rw [Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_left 2 (Nat.le_of_add_le_add_right hb)).trans_eq he.symm

end A401614

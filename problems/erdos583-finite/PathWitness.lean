import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Erdos583Finite

open SimpleGraph

/-- Edges traversed by a vertex list, in order. -/
def pathEdges {V : Type*} : List V → List (Sym2 V)
  | a :: b :: rest => s(a, b) :: pathEdges (b :: rest)
  | _ => []

/-- A nonempty list of distinct consecutive adjacent vertices gives a graph path. -/
theorem path_of_list {V : Type*} {G : SimpleGraph V} (a : V) (rest : List V)
    (adj : (a :: rest).IsChain G.Adj) (distinct : (a :: rest).Nodup) :
    ∃ b, ∃ p : G.Walk a b, p.IsPath ∧ p.support = a :: rest ∧
      p.edges = pathEdges (a :: rest) := by
  induction rest generalizing a with
  | nil =>
      exact ⟨a, .nil, Walk.IsPath.nil, rfl, rfl⟩
  | cons b tail ih =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp adj
      obtain ⟨ha, hb⟩ := List.nodup_cons.mp distinct
      obtain ⟨c, p, hp, hs, he⟩ := ih b htail hb
      refine ⟨c, .cons hab p, (Walk.cons_isPath_iff _ _).mpr ⟨hp, hs ▸ ha⟩, ?_, ?_⟩
      · simp [hs]
      · simp [pathEdges, he]

end Erdos583Finite

import PackedCheck
import PathWitness

namespace Erdos583Finite

open SimpleGraph

/-- Sorting a numeric edge has no effect on the corresponding unordered edge. -/
theorem vertexListEdges_unordered (path : List Nat) :
    (vertexListEdges path).map (fun e => s(e.1, e.2)) = pathEdges path := by
  induction path with
  | nil => rfl
  | cons u tail ih =>
    cases tail with
    | nil => rfl
    | cons v rest =>
      simp only [vertexListEdges, pathEdges, List.map_cons]
      rw [ih]
      congr 1
      by_cases h : u ≤ v
      · simp [min_eq_left h, max_eq_right h]
      · have hv : v ≤ u := (Nat.le_of_lt (Nat.lt_of_not_ge h))
        rw [min_eq_right hv, max_eq_left hv]
        exact Sym2.eq_swap

/-- A bounded numeric witness whose encoded edges are valid lifts to a distinct vertex chain. -/
theorem liftPath {n : Nat} {G : SimpleGraph (Fin n)} {path : List Nat}
    (bounds : ∀ v ∈ path, v < n) (distinct : path.Nodup)
    (edges : ∀ e ∈ vertexListEdges path, ∀ (hu : e.1 < n) (hv : e.2 < n),
      G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩) :
    ∃ lifted : List (Fin n), lifted.map Fin.val = path ∧
      lifted.Nodup ∧ lifted.IsChain G.Adj ∧
      (pathEdges lifted).map (Sym2.map Fin.val) =
        (vertexListEdges path).map (fun e => s(e.1, e.2)) := by
  obtain ⟨lifted, hlift⟩ := liftVertices path bounds
  let R (u v : Nat) := ∀ (hu : u < n) (hv : v < n), G.Adj ⟨u, hu⟩ ⟨v, hv⟩
  have chain : path.IsChain R :=
    chain_of_vertexListEdges (fun h hu hv => (h hv hu).symm) path edges
  refine ⟨lifted, hlift, List.Nodup.of_map _ (hlift ▸ distinct), ?_, ?_⟩
  · apply List.isChain_of_isChain_map (S := R) Fin.val (fun a b h => h a.isLt b.isLt)
    rwa [hlift]
  · rw [← pathEdges_map, hlift, vertexListEdges_unordered]

end Erdos583Finite

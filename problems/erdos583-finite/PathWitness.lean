import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace Erdos583Finite

open SimpleGraph

/-- Edges traversed by a vertex list, in order. -/
def pathEdges {V : Type*} : List V → List (Sym2 V)
  | a :: b :: rest => s(a, b) :: pathEdges (b :: rest)
  | _ => []

theorem pathEdges_map {V W : Type*} (f : V → W) (vertices : List V) :
    pathEdges (vertices.map f) = (pathEdges vertices).map (Sym2.map f) := by
  induction vertices with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.map_cons, pathEdges, Sym2.map_mk]
      simp only [List.map_cons] at ih
      rw [ih]

/-- Lift a numerical vertex list to the corresponding bounded vertex type. -/
theorem liftVertices {n : ℕ} (vertices : List ℕ)
    (bounds : ∀ v ∈ vertices, v < n) :
    ∃ lifted : List (Fin n), lifted.map Fin.val = vertices := by
  induction vertices with
  | nil => exact ⟨[], rfl⟩
  | cons v rest ih =>
    obtain ⟨lifted, h⟩ := ih (fun w hw => bounds w (List.mem_cons_of_mem _ hw))
    exact ⟨⟨v, bounds v (List.mem_cons_self ..)⟩ :: lifted, by simp [h]⟩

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

/-- A family of vertex lists with a disjoint edge cover gives a decomposition into paths. -/
theorem decomposition_of_lists {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (start : Fin k → V) (rest : Fin k → List V)
    (adj : ∀ i, (start i :: rest i).IsChain G.Adj)
    (distinct : ∀ i, (start i :: rest i).Nodup)
    (disjoint : ∀ i j, i ≠ j →
      Disjoint {e | e ∈ pathEdges (start i :: rest i)}
        {e | e ∈ pathEdges (start j :: rest j)})
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ pathEdges (start i :: rest i)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ p.toSubgraph = H) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧ D.card ≤ k := by
  classical
  have witnesses : ∀ i, ∃ H : G.Subgraph,
      (∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ p.toSubgraph = H) ∧
      H.edgeSet = {e | e ∈ pathEdges (start i :: rest i)} := by
    intro i
    obtain ⟨b, p, hp, _, he⟩ := path_of_list (start i) (rest i) (adj i) (distinct i)
    refine ⟨p.toSubgraph, ⟨start i, b, p, hp, rfl⟩, ?_⟩
    rw [Walk.edgeSet_toSubgraph]
    change {e | e ∈ p.edges} = _
    rw [he]
  choose H hPath hEdges using witnesses
  let D := Finset.univ.image H
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hPath i
  · intro J hJ K hK hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
    change Disjoint (H i).edgeSet (H j).edgeSet
    rw [hEdges, hEdges]
    exact disjoint i j (fun hij => hne (congrArg H hij))
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨J, _, he⟩
      exact J.edgeSet_subset he
    · intro he
      obtain ⟨i, hi⟩ := cover e he
      exact ⟨H i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hEdges i ▸ hi⟩
  · exact Finset.card_image_le.trans (by simp)

end Erdos583Finite

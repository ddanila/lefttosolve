import Mathlib
-- This fragment follows the merged statement in the checker input.

namespace MO498158

open OMA.S_mo_498158

private def tetra (e : Finset Vertex) : Finset Vertex := insert 6 (insert 7 e)

private theorem pure_joinEdge {edges : Finset (Finset Vertex)} (hne : edges.Nonempty)
    (hcard : ∀ e : ↥edges, (tetra e).card = 4) : PureThree (joinEdge edges) := by
  constructor
  · obtain ⟨e, he⟩ := hne
    exact ⟨tetra e, ⟨e, he, Finset.Subset.rfl⟩, hcard ⟨e, he⟩⟩
  · rintro s ⟨e, he, hs⟩
    exact ⟨tetra e, ⟨e, he, Finset.Subset.rfl⟩, hcard ⟨e, he⟩, hs⟩

private def adjacentOrSame (e f : Finset Vertex) : Prop :=
  tetra e = tetra f ∨ (tetra e ∩ tetra f).card = 3

private instance (e f : Finset Vertex) : Decidable (adjacentOrSame e f) := by
  unfold adjacentOrSame
  infer_instance

private theorem connected_joinEdge {edges : Finset (Finset Vertex)}
    (hcard : ∀ e : ↥edges, (tetra e).card = 4)
    (hub : ↥edges)
    (hpath : ∀ e : ↥edges, ∃ f : ↥edges, adjacentOrSame e f ∧ adjacentOrSame f hub) :
    FaceConnected (joinEdge edges) := by
  let R (a b : Finset Vertex) :=
    joinEdge edges a ∧ a.card = 4 ∧ joinEdge edges b ∧ b.card = 4 ∧ (a ∩ b).card = 3
  have hedge (e f : ↥edges) (h : adjacentOrSame e f) :
      Relation.ReflTransGen R (tetra e) (tetra f) := by
    rcases h with heq | hadj
    · rw [heq]
    · exact Relation.ReflTransGen.single
        ⟨⟨e, e.property, Finset.Subset.rfl⟩, hcard e,
          ⟨f, f.property, Finset.Subset.rfl⟩, hcard f, hadj⟩
  have hsym {a b} : R a b → R b a := by
    rintro ⟨ha, ha4, hb, hb4, hab⟩
    exact ⟨hb, hb4, ha, ha4, by rwa [Finset.inter_comm]⟩
  have toHub (s : Finset Vertex) (hs : joinEdge edges s) (h4 : s.card = 4) :
      Relation.ReflTransGen R s (tetra hub) := by
    obtain ⟨e, he, hse⟩ := hs
    have heq : s = tetra e := Finset.eq_of_subset_of_card_le hse (by rw [hcard ⟨e, he⟩, h4])
    obtain ⟨f, hsf, hfh⟩ := hpath ⟨e, he⟩
    rw [heq]
    exact (hedge ⟨e, he⟩ f hsf).trans (hedge f hub hfh)
  have reverse {a b} (path : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (hsym h)).trans ih
  intro s t hs hs4 ht ht4
  exact (toHub s hs hs4).trans (reverse (toHub t ht ht4))

private def neighbors (edges : Finset (Finset Vertex)) (v : Vertex) : Finset Vertex :=
  Finset.univ.filter fun w => v ≠ w ∧
    (edges.filter fun e => {v, w} ⊆ tetra e).Nonempty

private theorem mem_neighbors {edges : Finset (Finset Vertex)} {v w : Vertex} :
    w ∈ neighbors edges v ↔ v ≠ w ∧ joinEdge edges {v, w} := by
  unfold neighbors
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, e, he⟩
    exact ⟨hne, e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  · rintro ⟨hne, e, he, hsub⟩
    exact ⟨hne, e, Finset.mem_filter.mpr ⟨he, hsub⟩⟩

private theorem neighbors_card_eq {edges edges' : Finset (Finset Vertex)}
    (e : Equiv.Perm Vertex)
    (he : ∀ s, joinEdge edges s ↔ joinEdge edges' (s.map e.toEmbedding)) (v : Vertex) :
    (neighbors edges v).card = (neighbors edges' (e v)).card := by
  have hmap : (neighbors edges v).map e.toEmbedding = neighbors edges' (e v) := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_neighbors, mem_neighbors, ← e.injective.ne_iff]
    have h : joinEdge edges {v, w} ↔ joinEdge edges' {e v, e w} := by
      simpa [Finset.map_insert] using he {v, w}
    rw [h]
  rw [← hmap, Finset.card_map]

theorem pureA : PureThree (joinEdge edgesA) :=
  pure_joinEdge (by decide) (by decide +kernel)

theorem pureB : PureThree (joinEdge edgesB) :=
  pure_joinEdge (by decide) (by decide +kernel)

theorem connectedA : FaceConnected (joinEdge edgesA) :=
  connected_joinEdge (by decide +kernel) ⟨{0, 4}, by decide⟩ (by decide +kernel)

theorem connectedB : FaceConnected (joinEdge edgesB) :=
  connected_joinEdge (by decide +kernel) ⟨{0, 2}, by decide⟩ (by decide +kernel)

theorem not_isomorphic : ¬ Isomorphic (joinEdge edgesA) (joinEdge edgesB) := by
  rintro ⟨e, he⟩
  have hA : ∀ v, (neighbors edgesA v).card ≠ 3 := by decide +kernel
  have hB : (neighbors edgesB 3).card = 3 := by decide
  obtain ⟨v, hv⟩ := e.surjective 3
  exact hA v ((neighbors_card_eq e he v).trans (by rwa [hv]))

end MO498158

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

/-- Edges cannot occur in two different indexed paths of a duplicate-free cover. -/
theorem disjoint_encoded_paths (paths : List (List Nat))
    (unique : (paths.flatMap vertexListEdges).Nodup)
    (i j : Fin paths.length) (different : i ≠ j) :
    List.Disjoint (vertexListEdges paths[i]) (vertexListEdges paths[j]) := by
  have pairwise := (List.nodup_flatMap.mp unique).2
  rcases lt_or_gt_of_ne different with less | greater
  · exact List.pairwise_iff_getElem.mp pairwise i j i.isLt j.isLt less
  · exact (List.pairwise_iff_getElem.mp pairwise j i j.isLt i.isLt greater).symm

private theorem encoded_edge_order (path : List Nat) (p : Nat × Nat)
    (hp : p ∈ vertexListEdges path) : p.1 ≤ p.2 := by
  induction path with
  | nil => simp [vertexListEdges] at hp
  | cons a tail ih =>
    cases tail with
    | nil => simp [vertexListEdges] at hp
    | cons b rest =>
      simp only [vertexListEdges, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact le_trans (min_le_left _ _) (le_max_left _ _)
      · exact ih hp

/-- Lift an exact numeric edge cover to a graph decomposition. -/
theorem liftCover {n : Nat} {G : SimpleGraph (Fin n)} (paths : List (List Nat))
    (valid : ∀ path ∈ paths, 2 ≤ path.length ∧ (∀ v ∈ path, v < n) ∧ path.Nodup)
    (unique : (paths.flatMap vertexListEdges).Nodup)
    (covers : ∀ e : Sym2 (Fin n), e ∈ G.edgeSet ↔
      Sym2.map Fin.val e ∈ (paths.flatMap vertexListEdges).map (fun p => s(p.1, p.2))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ p.toSubgraph = H) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧ D.card ≤ paths.length := by
  classical
  have indexed : ∀ i : Fin paths.length, ∃ (start : Fin n) (rest : List (Fin n)),
      (start :: rest).IsChain G.Adj ∧ (start :: rest).Nodup ∧
      (pathEdges (start :: rest)).map (Sym2.map Fin.val) =
        (vertexListEdges paths[i]).map (fun p => s(p.1, p.2)) := by
    intro i
    obtain ⟨len, bounds, distinct⟩ := valid paths[i] (List.getElem_mem i.isLt)
    have hvalid : ∀ e ∈ vertexListEdges paths[i], ∀ (hu : e.1 < n) (hv : e.2 < n),
        G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
      intro e he hu hv
      apply (covers s(⟨e.1, hu⟩, ⟨e.2, hv⟩)).mpr
      exact List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨paths[i], List.getElem_mem i.isLt, he⟩, rfl⟩
    obtain ⟨lifted, hlift, hdistinct, hadj, hedges⟩ := liftPath bounds distinct hvalid
    cases lifted with
    | nil =>
      simp at hlift
      change 2 ≤ (paths[i.val]'i.isLt).length at len
      simp [hlift] at len
    | cons start rest => exact ⟨start, rest, hadj, hdistinct, hedges⟩
  choose start rest adj distinct edges using indexed
  apply decomposition_of_lists start rest adj distinct
  · intro i j hne
    refine Set.disjoint_left.mpr ?_
    intro e hi hj
    have mapped_i := List.mem_map_of_mem hi (f := Sym2.map Fin.val)
    have mapped_j := List.mem_map_of_mem hj (f := Sym2.map Fin.val)
    rw [edges i] at mapped_i
    rw [edges j] at mapped_j
    obtain ⟨p, hp, he⟩ := List.mem_map.mp mapped_i
    obtain ⟨q, hq, hf⟩ := List.mem_map.mp mapped_j
    have eq : p = q := by
      have hporder := encoded_edge_order _ _ hp
      have hqorder := encoded_edge_order _ _ hq
      rcases Sym2.mk_eq_mk_iff.mp (he.trans hf.symm) with eq | swap
      · exact eq
      · have fst := congrArg Prod.fst swap
        have snd := congrArg Prod.snd swap
        change p.1 = q.2 at fst
        change p.2 = q.1 at snd
        exact Prod.ext (by omega) (by omega)
    exact (disjoint_encoded_paths paths unique i j hne) hp (eq ▸ hq)
  · intro e he
    obtain ⟨p, hp, hpmap⟩ := List.mem_map.mp ((covers e).mp he)
    obtain ⟨path, hpath, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpath
    let j : Fin paths.length := ⟨i, hi⟩
    have hm : Sym2.map Fin.val e ∈ (pathEdges (start j :: rest j)).map (Sym2.map Fin.val) := by
      rw [edges j]
      exact List.mem_map.mpr ⟨p, hp, hpmap⟩
    obtain ⟨e', he', eq⟩ := List.mem_map.mp hm
    exact ⟨j, (Sym2.map.injective Fin.val_injective eq) ▸ he'⟩

/-- The mask of a graph on bounded vertices, without loop or reverse-edge duplicates. -/
noncomputable def maskOf {n : Nat} (G : SimpleGraph (Fin n)) : Nat := by
  classical
  exact encodeGraph n fun (u, v) =>
    if hu : u < n then
      if hv : v < n then decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false
    else false

theorem mem_maskOf_edges {n : Nat} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (u.val, v.val) ∈ graphEdges n (maskOf G) ↔ u < v ∧ G.Adj u v := by
  classical
  rw [maskOf, mem_graphEdges_encode]
  simp [possibleEdges, u.isLt, v.isLt]

theorem maskOf_cover {n : Nat} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ G.edgeSet ↔ Sym2.map Fin.val e ∈
      (graphEdges n (maskOf G)).map (fun p => s(p.1, p.2)) := by
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro adj
      change G.Adj u v at adj
      by_cases h : u < v
      · exact List.mem_map.mpr ⟨(u.val, v.val), (mem_maskOf_edges G u v).mpr ⟨h, adj⟩, rfl⟩
      · have hv : v < u := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm adj.ne)
        exact List.mem_map.mpr ⟨(v.val, u.val),
          (mem_maskOf_edges G v u).mpr ⟨hv, adj.symm⟩, Sym2.eq_swap⟩
    · intro mem
      obtain ⟨⟨a, b⟩, hab, eq⟩ := List.mem_map.mp mem
      change s(a, b) = s(u.val, v.val) at eq
      rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u.val,v.val))).mp eq with same | swap
      · cases same
        exact (mem_maskOf_edges G u v).mp hab |>.2
      · change (a,b) = (v.val,u.val) at swap
        cases swap
        exact ((mem_maskOf_edges G v u).mp hab |>.2).symm

/-- A checked cut row cannot occur for a connected input graph. -/
theorem connected_row_is_path {n : Nat} {G : SimpleGraph (Fin n)} (connected : G.Connected)
    (row : List Char) (accepted : checkRow n (maskOf G) row = true) :
    isCutRow row = false := by
  by_contra h
  have cutRow : isCutRow row = true := Bool.eq_true_of_not_eq_false h
  let cut := decodeCut row
  have check : checkCut n (graphEdges n (maskOf G)) cut = true := by
    simpa [checkRow, cutRow, cut] using accepted
  simp only [checkCut, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq] at check
  obtain ⟨⟨⟨u, hu, inside⟩, ⟨v, hv, outside⟩⟩, closed⟩ := check
  have same {a b : Fin n} (adj : G.Adj a b) :
      cut.contains a.val = cut.contains b.val := by
    rcases lt_or_gt_of_ne adj.ne with less | greater
    · exact closed _ ((mem_maskOf_edges G a b).mpr ⟨less, adj⟩)
    · exact (closed _ ((mem_maskOf_edges G b a).mpr ⟨greater, adj.symm⟩)).symm
  have follows {a b : Fin n} (walk : G.Walk a b) :
      cut.contains a.val = cut.contains b.val := by
    induction walk with
    | nil => rfl
    | cons adj _ ih => exact (same adj).trans ih
  obtain ⟨walk⟩ := connected.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have eq := follows walk
  change cut.contains u = cut.contains v at eq
  rw [← eq, inside] at outside
  contradiction

/-- An accepted row with path witnesses proves the formal graph decomposition bound. -/
theorem liftCheckedRow {n : Nat} (G : SimpleGraph (Fin n)) (row : List Char)
    (accepted : checkRow n (maskOf G) row = true)
    (pathRow : isCutRow row = false) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ p.toSubgraph = H) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧ D.card ≤ n / 2 := by
  obtain ⟨count, valid, perm⟩ := checkRow_edges accepted pathRow
  have unique := perm.nodup_iff.mpr (graphEdges_nodup n (maskOf G))
  have covers (e : Sym2 (Fin n)) : e ∈ G.edgeSet ↔
      Sym2.map Fin.val e ∈ ((decodePaths row).flatMap vertexListEdges).map
        (fun p => s(p.1, p.2)) :=
    (maskOf_cover G e).trans ((perm.map _).mem_iff.symm)
  obtain ⟨D, paths, disjoint, cover, bound⟩ := liftCover (decodePaths row) valid unique covers
  exact ⟨D, paths, disjoint, cover, bound.trans count⟩

end Erdos583Finite

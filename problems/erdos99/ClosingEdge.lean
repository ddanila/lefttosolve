import ComponentCount
import FaceComponents

namespace Erdos99Local

open SimpleGraph Set

/-- Index the simple path from the second endpoint back to the first.
Cyclic successor follows only old edges except at the wrap, which
is the proposed edge. -/
theorem reachable_closing_polygon {V : Type*} (G : SimpleGraph V)
    {a b : V} (reachable : G.Reachable b a) :
    ∃ (n : ℕ) (vertices : Fin (n + 1) → V), Function.Injective vertices ∧
      vertices (Fin.last n) = a ∧ vertices (finRotate (n + 1) (Fin.last n)) = b ∧
      ∀ i ≠ Fin.last n, G.Adj (vertices i) (vertices (finRotate (n + 1) i)) := by
  obtain ⟨p, path⟩ := reachable.exists_isPath
  let vertices (i : Fin (p.length + 1)) := p.getVert i.val
  refine ⟨p.length, vertices, ?_, ?_, ?_, ?_⟩
  · intro i j h
    let idx : Fin (p.length + 1) ≃ Fin p.support.length :=
      finCongr p.length_support.symm
    apply idx.injective
    apply List.nodup_iff_injective_getElem.mp path.support_nodup
    change p.support[(idx i).val] = p.support[(idx j).val]
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
    exact h
  · exact p.getVert_of_length_le le_rfl
  · have zero : finRotate (p.length + 1) (Fin.last p.length) = 0 := by
      apply Fin.ext
      rw [coe_finRotate, if_pos rfl]
      rfl
    rw [zero]
    exact p.getVert_zero
  · intro i hi
    change G.Adj (p.getVert i.val) (p.getVert (finRotate (p.length + 1) i).val)
    rw [coe_finRotate_of_ne_last hi]
    exact p.adj_getVert_succ (Fin.val_lt_last hi)

/-- Strict growth of the complement-component count when adding a
segment to a geometric graph that already connects its endpoints.
The new segment has an interior point in the old complement, and
all old edge segments are excluded from that complement. -/
theorem reachable_edge_insertion_increases_components {V : Type*} (G : SimpleGraph V)
    (point : V → ℂ) {a b : V} {s : ℝ} {old : Set ℂ}
    (reachable : G.Reachable b a) (hopen : IsOpen old)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hab : point a ≠ point b)
    (hfree : AffineMap.lineMap (point a) (point b) s ∈ old)
    (edgeAbsent : ∀ ⦃u w⦄, G.Adj u w → segment ℝ (point u) (point w) ⊆ oldᶜ)
    [Finite (componentFamily old)]
    [Finite (componentFamily (old ∩ (segment ℝ (point a) (point b))ᶜ))] :
    Nat.card (componentFamily old) <
      Nat.card (componentFamily (old ∩ (segment ℝ (point a) (point b))ᶜ)) := by
  obtain ⟨n, vertices, _, first, last, adj⟩ := reachable_closing_polygon G reachable
  let i := Fin.last n
  let next := finRotate (n + 1)
  have oldSeg (j : Fin (n + 1)) (hj : j ≠ i) :
      segment ℝ (point (vertices j)) (point (vertices (next j))) ⊆ oldᶜ :=
    edgeAbsent (adj j hj)
  have hEdge : (point ∘ vertices) i ≠ (point ∘ vertices) (next i) := by
    change point (vertices (Fin.last n)) ≠ point (vertices (finRotate (n + 1) (Fin.last n)))
    rwa [first, last]
  have eqSeg : segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)) =
      segment ℝ (point a) (point b) := by
    change segment ℝ (point (vertices (Fin.last n))) (point (vertices (finRotate _ (Fin.last n)))) = _
    rw [first, last]
  have eqPoint : AffineMap.lineMap ((point ∘ vertices) i) ((point ∘ vertices) (next i)) s =
      AffineMap.lineMap (point a) (point b) s := by
    change AffineMap.lineMap (point (vertices (Fin.last n)))
      (point (vertices (finRotate _ (Fin.last n)))) s = _
    rw [first, last]
  have excluded : old ∩ (segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)))ᶜ ⊆
      (⋃ j, segment ℝ ((point ∘ vertices) j) ((point ∘ vertices) (next j)))ᶜ := by
    intro z hz hpoly
    obtain ⟨j, hj⟩ := mem_iUnion.mp hpoly
    by_cases h : j = i
    · exact hz.2 (h ▸ hj)
    · exact oldSeg j h hj hz.1
  let _ : Finite (componentFamily
      (old ∩ (segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)))ᶜ)) := by
    rw [eqSeg]
    infer_instance
  have increase := polygon_edge_insertion_increases_components (point ∘ vertices) next i
    hopen hs hEdge (eqPoint.symm ▸ hfree)
    (fun j hj h => oldSeg j hj h (eqPoint.symm ▸ hfree)) excluded
  simpa only [eqSeg] using increase

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ)

def contactDrawing : Set ℂ :=
  ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2

theorem finite_contact_components (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart) :
    Finite (componentFamily (contactDrawing G point)ᶜ) := by
  obtain ⟨_, anchor, _, outside, _, covers⟩ :=
    contact_face_components_surjective G point injective unit separated incident edge
  let f : G.Dart → componentFamily (contactDrawing G point)ᶜ := fun d =>
    ⟨connectedComponentIn _ (anchor d), ⟨⟨anchor d, outside d⟩, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨_, ⟨x, rfl⟩⟩
  obtain ⟨d, hd⟩ := covers x x.property
  exact ⟨d, Subtype.ext hd.symm⟩

theorem mem_contactDrawing {z : ℂ} : z ∈ contactDrawing G point ↔
    ∃ u v, G.Adj u v ∧ z ∈ segment ℝ (point u) (point v) := by
  constructor
  · intro hz
    obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hz
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨_, _, d.adj, h⟩
  · rintro ⟨u, v, huv, h⟩
    exact mem_iUnion₂.mpr ⟨(point u, point v),
      Finset.mem_image.mpr ⟨⟨(u,v), huv⟩, Finset.mem_univ _, rfl⟩, h⟩

/-- Adding a missing unit edge between connected vertices of a finite
contact drawing with no isolated vertices creates at least one region. -/
theorem contact_insertion_increases_components (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b : V} (reachable : G.Reachable b a) (missing : ¬ G.Adj a b)
    (added : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (unit : ∀ ⦃v w⦄, H.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ w, G.Adj v w) :
    Nat.card (componentFamily (contactDrawing G point)ᶜ) <
      Nat.card (componentFamily (contactDrawing H point)ᶜ) := by
  have sub : G ≤ H := fun u v h => (added u v).mpr (.inl h)
  have ab := (added a b).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have inj : Function.Injective point := by
    intro x y he
    by_contra h
    have bad := separated h
    norm_num [he] at bad
  have inc (K : SimpleGraph V) (hk : G ≤ K) (v : V) : ∃ d : K.Dart, d.fst = v := by
    obtain ⟨w, hw⟩ := incident v
    exact ⟨⟨(v,w), hk hw⟩, rfl⟩
  obtain ⟨d, _⟩ := inc G le_rfl a
  have oldUnit : ∀ ⦃u v⦄, G.Adj u v → dist (point u) (point v) = 1 :=
    fun _ _ h => unit (sub h)
  have finiteOld := finite_contact_components G point inj oldUnit separated (inc G le_rfl) d
  have eq : (contactDrawing H point)ᶜ =
      (contactDrawing G point)ᶜ ∩ (segment ℝ (point a) (point b))ᶜ := by
    rw [← compl_union]
    congr 1
    ext z
    simp only [mem_union, mem_contactDrawing, added]
    constructor
    · rintro ⟨u,v,h|⟨rfl,rfl⟩|⟨rfl,rfl⟩,hz⟩
      · exact .inl ⟨u,v,h,hz⟩
      · exact .inr hz
      · right; rwa [segment_symm]
    · rintro (⟨u,v,h,hz⟩|hz)
      · exact ⟨u,v,.inl h,hz⟩
      · exact ⟨a,b,.inr (.inl ⟨rfl,rfl⟩),hz⟩
  have finiteNew : Finite (componentFamily
      ((contactDrawing G point)ᶜ ∩ (segment ℝ (point a) (point b))ᶜ)) := by
    rw [← eq]
    exact finite_contact_components H point inj unit separated (inc H sub) ⟨(a,b),ab⟩
  have closed : IsClosed (contactDrawing G point) := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  rw [eq]
  apply reachable_edge_insertion_increases_components G point reachable closed.isOpen_compl
    (s := 1/2) (by constructor <;> norm_num) (inj.ne ab.ne)
  · intro hit
    obtain ⟨u,v,h,hz⟩ := (mem_contactDrawing G point).mp hit
    have meet := (contact_segments_meet_at_vertex (unit ab) (oldUnit h) (by
      intro x hx y hy ne
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact separated (fun e => ne (congrArg point e))) (by
      simp only [inj.eq_iff]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact missing h
      · exact missing h.symm) (by
      rw [segment_eq_image_lineMap]
      exact ⟨1/2, by constructor <;> norm_num, rfl⟩) hz).1
    norm_num [inj.ne ab.ne] at meet
  · intro u v h z hz
    exact fun outside => outside ((mem_contactDrawing G point).mpr ⟨u,v,h,hz⟩)

#print axioms reachable_closing_polygon
#print axioms reachable_edge_insertion_increases_components
#print axioms finite_contact_components
#print axioms contact_insertion_increases_components

/-- Euler's lower bound for connected straight-line contact drawings.
A maximal connected subgraph satisfying the bound contains every edge,
since a missing edge increases both sides by at least the required amount. -/
theorem contact_component_lower_bound [Nontrivial V] (conn : G.Connected)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    G.edgeFinset.card + 2 ≤ Fintype.card V +
      Nat.card (componentFamily (contactDrawing G point)ᶜ) := by
  classical
  let good : Set (SimpleGraph V) := {K | K ≤ G ∧ K.Connected ∧
    K.edgeFinset.card + 2 ≤ Fintype.card V +
      Nat.card (componentFamily (contactDrawing K point)ᶜ)}
  have seed : good.Nonempty := by
    obtain ⟨T, sub, tree⟩ := conn.exists_isTree_le
    refine ⟨T, sub, tree.connected, ?_⟩
    have inc (v : V) : ∃ d : T.Dart, d.fst = v := by
      obtain ⟨w, hw⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v
      exact ⟨⟨(v,w), hw⟩, rfl⟩
    obtain ⟨v⟩ := conn.nonempty
    obtain ⟨d, _⟩ := inc v
    have inj : Function.Injective point := by
      intro x y he
      by_contra h
      have bad := separated h
      norm_num [he] at bad
    have tu : ∀ ⦃u w⦄, T.Adj u w → dist (point u) (point w) = 1 :=
      fun _ _ h => unit (sub h)
    have fin := finite_contact_components T point inj tu separated inc d
    obtain ⟨_, anchor, _, out, _, _⟩ :=
      contact_face_components_surjective T point inj tu separated inc d
    have inhabited : Nonempty (componentFamily (contactDrawing T point)ᶜ) :=
      ⟨⟨connectedComponentIn _ (anchor d), ⟨⟨anchor d, out d⟩, rfl⟩⟩⟩
    have pos := Nat.card_pos (α := componentFamily (contactDrawing T point)ᶜ)
    have count := tree.card_edgeFinset
    omega
  obtain ⟨K, ⟨sub, connected, bound⟩, maximal⟩ := good.toFinite.exists_maximal seed
  have eq : K = G := by
    refine le_antisymm sub ?_
    intro a b hab
    by_contra missing
    let H := K ⊔ edge a b
    have le : K ≤ H := le_sup_left
    have upper : H ≤ G := sup_le sub ((edge_le_iff G).mpr (.inr hab))
    have added (u v : V) : H.Adj u v ↔ K.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      simp only [H, sup_adj, edge_adj]
      have ne := hab.ne
      grind
    have increase := contact_insertion_increases_components K point H
      (connected b a) missing added (fun _ _ h => unit (upper h)) separated
      connected.preconnected.exists_adj_of_nontrivial
    have more : H.edgeFinset.card = K.edgeFinset.card + 1 :=
      K.card_edgeFinset_sup_edge missing hab.ne
    have next : H ∈ good := by
      refine ⟨upper, connected.mono le, ?_⟩
      have step : H.edgeFinset.card + 2 ≤ Fintype.card V +
          Nat.card (componentFamily (contactDrawing H point)ᶜ) := by omega
      convert! step using 2 <;> congr 6
      exact Subsingleton.elim _ _
    exact missing (maximal next le ((added a b).mpr (.inr (.inl ⟨rfl,rfl⟩))))
  subst K
  convert! bound

#print axioms contact_component_lower_bound

end Erdos99Local

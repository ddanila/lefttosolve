import AngularRotation
import FaceWalks
import LocalGeometry
import SectorOverlap

namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace ComplexConjugate Topology

/-- Along a directed edge, use the normal pointing to its right.
When turning counterclockwise from the incoming dart's reverse to
the outgoing dart, this rule keeps the same complement component. -/
theorem contact_corner_preserves_component {a p b x y : ℂ}
    (edges : Finset (ℂ × ℂ))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1)
    {lo hi : ℝ} (hangle : lo < hi)
    (lower : Complex.exp (lo * Complex.I) = a - p)
    (upper : Complex.exp (hi * Complex.I) = b - p)
    (gap : ∀ θ ∈ Ioo lo hi, ∀ e ∈ edges,
      (e.1 = p → Complex.exp (θ * Complex.I) ≠ e.2 - p) ∧
      (e.2 = p → Complex.exp (θ * Complex.I) ≠ e.1 - p))
    (hx : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a p s + t • (-(Complex.I * (p - a))) ∈
        connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ x)
    (hy : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap p b s + t • (-(Complex.I * (b - p))) ∈
        connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ y) :
    connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ x =
      connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ y := by
  obtain ⟨ρ, hρ, _, safe, _⟩ := contact_vertex_sector edges unitLength separated hangle gap
  let s := min ρ 1 / 2
  have hs : 0 < s := half_pos (lt_min hρ zero_lt_one)
  have hsρ : s < ρ := by dsimp [s]; linarith [min_le_left ρ 1]
  have hs₁ : s < 1 := by dsimp [s]; linarith [min_le_right ρ 1]
  obtain ⟨εx, hεx, nearX⟩ := hx (1 - s) ⟨by linarith, by linarith⟩
  obtain ⟨εy, hεy, nearY⟩ := hy s ⟨hs, hs₁⟩
  apply corner_side_components_eq hangle ⟨hs, hsρ⟩ ⟨hs, hsρ⟩ safe
  · refine ⟨εx, hεx, fun t ht => ?_⟩
    rw [lower]
    have h := nearX t ht
    rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module'] at h
    rw [show -(Complex.I * (p - a)) = Complex.I * (a - p) by ring,
      add_comm (s • (a - p)) p] at h
    exact h
  · refine ⟨εy, hεy, fun t ht => ?_⟩
    rw [upper]
    have h := nearY t ht
    rw [AffineMap.lineMap_apply_module', add_comm (s • (b - p)) p] at h
    exact h

/-- The drawing can keep both orientations of each contact edge.
Their closed segments coincide, so the union is unaffected. -/
noncomputable def contactEdgePairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (point : V → ℂ) : Finset (ℂ × ℂ) :=
  Finset.univ.image (fun d : G.Dart => (point d.fst, point d.snd))

/-- The angular order produces a face successor that preserves the
right-side complement component. Each dart's anchor is specified
by sufficiently small right-normal offsets at every interior point. -/
theorem contact_face_successor_preserves_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (anchor : G.Dart → ℂ)
    (rightSide : ∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ
              (anchor d)) :
    ∃ rotation : ∀ v, Equiv.Perm (G.neighborSet v),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      ∀ d f : G.Dart, (faceSuccessor rotation).SameCycle d f →
        connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ (anchor d) =
          connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ
            (anchor f) := by
  obtain ⟨rotation, orbit, ordered⟩ := contact_graph_angular_rotations G point injective unit
  let component (d : G.Dart) :=
    connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ (anchor d)
  have step (d : G.Dart) : component d = component (faceSuccessor rotation d) := by
    let next := faceSuccessor rotation d
    let incoming : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
    obtain ⟨lo, hi, hangle, lower, upper, gap⟩ := ordered d.snd incoming
    have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
        ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
      exact ⟨f, hf⟩
    have hgap (θ : ℝ) (hθ : θ ∈ Ioo lo hi) (e : ℂ × ℂ) (he : e ∈ contactEdgePairs G point) :
        (e.1 = point d.snd → Complex.exp (θ * Complex.I) ≠ e.2 - point d.snd) ∧
        (e.2 = point d.snd → Complex.exp (θ * Complex.I) ≠ e.1 - point d.snd) := by
      obtain ⟨f, rfl⟩ := membership he
      constructor
      · intro h
        have heq := injective h
        exact gap θ hθ ⟨f.snd, heq ▸ f.adj⟩
      · intro h
        have heq := injective h
        exact gap θ hθ ⟨f.fst, heq ▸ f.adj.symm⟩
    refine contact_corner_preserves_component (contactEdgePairs G point) ?_ ?_ hangle lower upper
      hgap (rightSide d) ?_
    · intro e he
      obtain ⟨f, rfl⟩ := membership he
      exact unit f.adj
    · intro e he h
      obtain ⟨f, rfl⟩ := membership he
      exact separated (fun heq => h (congrArg point heq))
    · have hs := rightSide next
      unfold next at hs
      rw [faceSuccessor_fst] at hs
      exact hs
  refine ⟨rotation, orbit, fun d f hf => ?_⟩
  obtain ⟨n, hn⟩ := hf.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  rw [← hn]
  clear hn hf f
  change component d = component ((faceSuccessor rotation)^[n] d)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step _)

private theorem contact_edge_rest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (d : G.Dart) :
    let a := point d.fst
    let b := point d.snd
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ rest : Finset (ℂ × ℂ), segment ℝ a b ∪ (⋃ e ∈ rest, segment ℝ e.1 e.2) = drawing ∧
      (∀ e ∈ rest, dist e.1 e.2 = 1) ∧
      (∀ e ∈ rest, ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1))) ∧
      (∀ e ∈ rest, ∀ x ∈ ({a,b} : Set ℂ), ∀ y ∈ ({e.1,e.2} : Set ℂ),
        x ≠ y → 1 ≤ dist x y) := by
  classical
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
      ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
    exact ⟨f, hf⟩
  let a := point d.fst
  let b := point d.snd
  let same (e : ℂ × ℂ) := (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)
  let rest := (contactEdgePairs G point).filter (fun e => ¬ same e)
  have edge : (a, b) ∈ contactEdgePairs G point := Finset.mem_image.mpr ⟨d, by simp, rfl⟩
  have union : segment ℝ a b ∪ (⋃ e ∈ rest, segment ℝ e.1 e.2) = drawing := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact Set.mem_iUnion₂.mpr ⟨(a, b), edge, hq⟩
      · obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp hq
        exact Set.mem_iUnion₂.mpr ⟨e, (Finset.mem_filter.mp he).1, h⟩
    · intro hq
      obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp hq
      by_cases hs : same e
      · left
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rwa [h₁, h₂]
        · rwa [h₁, h₂, segment_symm]
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hs⟩, h⟩)
  have unitRest (e : ℂ × ℂ) (he : e ∈ rest) : dist e.1 e.2 = 1 := by
    obtain ⟨f, rfl⟩ := membership (Finset.mem_filter.mp he).1
    exact unit f.adj
  have other (e : ℂ × ℂ) (he : e ∈ rest) : ¬ same e := (Finset.mem_filter.mp he).2
  have sep (e : ℂ × ℂ) (he : e ∈ rest) (x : ℂ) (hx : x ∈ ({a,b} : Set ℂ))
      (y : ℂ) (hy : y ∈ ({e.1,e.2} : Set ℂ)) (hne : x ≠ y) : 1 ≤ dist x y := by
    obtain ⟨f, rfl⟩ := membership (Finset.mem_filter.mp he).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact separated (fun heq => hne (congrArg point heq))
  exact ⟨rest, union, unitRest, other, sep⟩

/-- The right-side anchors exist for every dart of a finite
unit-contact graph. Both orientations of the selected edge are
removed before applying the isolated-edge strip construction. -/
theorem contact_graph_right_side_anchors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ anchor : G.Dart → ℂ, ∀ d : G.Dart,
      anchor d ∈ drawingᶜ ∧
      segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ (anchor d)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d) := by
  classical
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have one (d : G.Dart) :
      ∃ x ∈ drawingᶜ,
        segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ x) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈
              connectedComponentIn drawingᶜ x := by
    obtain ⟨rest, union, unitRest, other, sep⟩ := contact_edge_rest G point unit separated d
    let a := point d.fst
    let b := point d.snd
    have hab : dist a b = 1 := unit d.adj
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
    have hn : -(Complex.I * (b - a)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hne)
    have ortho : ⟪b - a, -(Complex.I * (b - a))⟫_ℝ = 0 := by
      rw [inner_neg_right]
      exact neg_eq_zero.mpr (real_inner_I_smul_self ℂ (b - a))
    have result := contact_edge_side_component rest hab hn ortho unitRest other sep
    rw [union] at result
    exact result
  choose anchor property using one
  exact ⟨anchor, property⟩

/-- Each face walk of a finite unit-contact drawing has a verified
right-side complement component. The component closure contains
every edge of the walk. -/
theorem contact_face_component_labels {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (anchor : G.Dart → ℂ),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, anchor d ∈ drawingᶜ) ∧
      ∀ d f, (faceSuccessor rotation).SameCycle d f →
        segment ℝ (point f.fst) (point f.snd) ⊆ closure (connectedComponentIn drawingᶜ (anchor d)) := by
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    injective unit separated anchor (fun d => (ha d).2.2)
  refine ⟨rotation, anchor, orbit, (fun d => (ha d).1), ?_⟩
  intro d f hf
  rw [same d f hf]
  exact (ha f).2.1

/-- A complement component of a closed planar drawing has an
accumulation point on the drawing outside any countable exception
set, provided the drawing contains a point outside that set. -/
theorem component_closure_meets_drawing_away {drawing exceptions : Set ℂ} {x : ℂ}
    (closed : IsClosed drawing) (countable : exceptions.Countable)
    (hx : x ∈ drawingᶜ) (hxe : x ∉ exceptions)
    (existsDrawing : (drawing \ exceptions).Nonempty) :
    (closure (connectedComponentIn drawingᶜ x) ∩ (drawing \ exceptions)).Nonempty := by
  let C := connectedComponentIn drawingᶜ x
  have xIn : x ∈ C := mem_connectedComponentIn hx
  have openC : IsOpen C := closed.isOpen_compl.connectedComponentIn
  have relative : closure C ∩ drawingᶜ ⊆ C := by
    rintro q ⟨hq, houtside⟩
    have neigh := connectedComponentIn_mem_nhds (closed.isOpen_compl.mem_nhds houtside)
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hq _ neigh
    have same := (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hz).symm
    change q ∈ connectedComponentIn drawingᶜ x
    rw [same]
    exact mem_connectedComponentIn houtside
  by_contra h
  have inside : closure C ∩ exceptionsᶜ ⊆ C := by
    rintro q ⟨hcl, hnot⟩
    apply relative
    refine ⟨hcl, fun hdraw => ?_⟩
    exact h ⟨q, hcl, hdraw, hnot⟩
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hconn := (countable.isPathConnected_compl_of_one_lt_rank rank).isConnected.isPreconnected
  have all := hconn.subset_of_closure_inter_subset openC ⟨x, hxe, xIn⟩ inside
  obtain ⟨q, hq, hqe⟩ := existsDrawing
  exact connectedComponentIn_subset _ _ (all hqe) hq

/-- Every complement component of a nonempty finite unit-contact
drawing touches the interior of a contact edge. -/
theorem contact_component_closure_meets_edge_interior {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v)
    (edge : G.Dart) {x : ℂ}
    (hx : x ∈ (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ) :
    ∃ d : G.Dart, (closure (connectedComponentIn
      (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ x) ∩
        openSegment ℝ (point d.fst) (point d.snd)).Nonempty := by
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have closed : IsClosed drawing := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have verticesDrawn : range point ⊆ drawing := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨d, hd⟩ := incident v
    exact Set.mem_iUnion₂.mpr ⟨(point d.fst, point d.snd),
      Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩, hd ▸ left_mem_segment ℝ _ _⟩
  let a := point edge.fst
  let b := point edge.snd
  let mid := AffineMap.lineMap a b (1 / 2 : ℝ)
  have hab : dist a b = 1 := unit edge.adj
  have ab : a ≠ b := by intro h; simp [h] at hab
  have hm : mid ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨1 / 2, by norm_num, rfl⟩
  have notVertex : mid ∉ range point := by
    rintro ⟨v, hv⟩
    have sep (h : mid ≠ a) : 1 ≤ dist mid a := by
      rw [← hv]
      exact separated (fun he => h (hv ▸ congrArg point he))
    have ends := contact_segment_vertex hab sep hm
    simp [mid, ab] at ends
  have existsDrawing : (drawing \ range point).Nonempty :=
    ⟨mid, Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩, hm⟩,
      notVertex⟩
  obtain ⟨q, hq, hqd, hvertex⟩ := component_closure_meets_drawing_away closed
    (Set.finite_range point).countable hx (fun hv => hx (verticesDrawn hv)) existsDrawing
  obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hqd
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  rw [← insert_endpoints_openSegment] at hseg
  simp only [Set.mem_insert_iff] at hseg
  rcases hseg with h | h | h
  · exact (hvertex ⟨d.fst, h.symm⟩).elim
  · exact (hvertex ⟨d.snd, h.symm⟩).elim
  · exact ⟨d, q, hq, h⟩

/-- The two normal strips and their common edge cover a neighborhood
of every interior parameter. A component accumulating at that
parameter must therefore be the component of one of the strips. -/
theorem accumulating_component_is_edge_side {drawing : Set ℂ} {a b x left right : ℂ}
    {l s r ε₁ ε₂ : ℝ} (hab : dist a b = 1) (hl : 0 ≤ l) (hr : r ≤ 1) (hs : s ∈ Ioo l r)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (edgeIn : segment ℝ a b ⊆ drawing)
    (hacc : AffineMap.lineMap a b s ∈ closure (connectedComponentIn drawingᶜ x))
    (strip₁ : (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 +
        z.2 • (Complex.I * (b - a))) '' (Icc l r ×ˢ Ioo 0 ε₁) ⊆
          connectedComponentIn drawingᶜ left)
    (strip₂ : (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 +
        z.2 • (-(Complex.I * (b - a)))) '' (Icc l r ×ˢ Ioo 0 ε₂) ⊆
          connectedComponentIn drawingᶜ right) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ left ∨
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ right := by
  let u := b - a
  let coords := fun z : ℂ => (z - a) * conj u
  have hc : Continuous coords := by dsimp [coords]; fun_prop
  have normU : ‖u‖ = 1 := by rw [show u = b - a from rfl, ← dist_eq_norm, _root_.dist_comm b a, hab]
  have mulU : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, normU]
    norm_num
  have decode (z : ℂ) : a + (coords z).re • u + (coords z).im • (Complex.I * u) = z := by
    simp only [Complex.real_smul]
    calc
      _ = a + ((↑(coords z).re : ℂ) + ↑(coords z).im * Complex.I) * u := by ring
      _ = a + coords z * u := by rw [Complex.re_add_im]
      _ = a + (z - a) * (u * conj u) := by dsimp [coords]; ring
      _ = z := by rw [mulU, mul_one]; abel
  have center : coords (AffineMap.lineMap a b s) = (s : ℂ) := by
    dsimp [coords]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul]
    change (s : ℂ) * u * conj u = _
    rw [mul_assoc, mulU, mul_one]
  let neighborhood := {z : ℂ | (coords z).re ∈ Ioo l r ∧ (coords z).im ∈ Ioo (-ε₂) ε₁}
  have openN : IsOpen neighborhood :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp hc)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp hc))
  have centerIn : AffineMap.lineMap a b s ∈ neighborhood := by
    change (coords _).re ∈ Ioo l r ∧ (coords _).im ∈ Ioo (-ε₂) ε₁
    rw [center, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hs, ⟨neg_lt_zero.mpr hε₂, hε₁⟩⟩
  obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hacc neighborhood (openN.mem_nhds centerIn)
  have he := decode z
  have bounds : (coords z).re ∈ Icc l r := ⟨hz.1.1.le, hz.1.2.le⟩
  rcases lt_trichotomy (coords z).im 0 with hneg | hzero | hpos
  · have hin : z ∈ connectedComponentIn drawingᶜ right := by
      apply strip₂
      refine ⟨((coords z).re, -(coords z).im), ⟨bounds, ⟨neg_pos.mpr hneg, ?_⟩⟩, ?_⟩
      · linarith [hz.2.1]
      · dsimp only
        rw [AffineMap.lineMap_apply_module', add_comm _ a, neg_smul, smul_neg, neg_neg]
        exact he
    exact Or.inr ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hin).symm)
  · have on : z ∈ segment ℝ a b := by
      rw [segment_eq_image_lineMap]
      refine ⟨(coords z).re, ⟨hl.trans bounds.1, bounds.2.trans hr⟩, ?_⟩
      rw [hzero, zero_smul, add_zero] at he
      rw [AffineMap.lineMap_apply_module', add_comm _ a]
      exact he
    exact (connectedComponentIn_subset _ _ hzC (edgeIn on)).elim
  · have hin : z ∈ connectedComponentIn drawingᶜ left := by
      apply strip₁
      refine ⟨((coords z).re, (coords z).im), ⟨bounds, ⟨hpos, hz.2.2⟩⟩, ?_⟩
      dsimp only
      rw [AffineMap.lineMap_apply_module', add_comm _ a]
      exact he
    exact Or.inl ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hin).symm)

/-- A component touching an edge interior takes one of that edge's two labels. -/
theorem contact_component_at_edge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (anchor : G.Dart → ℂ) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    (∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d)) →
    ∀ (x : ℂ) (d : G.Dart) (q : ℂ), q ∈ closure (connectedComponentIn drawingᶜ x) →
      q ∈ openSegment ℝ (point d.fst) (point d.snd) →
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d.symm) ∨
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d) := by
  intro drawing side x d q hq hqEdge
  let a := point d.fst
  let b := point d.snd
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ a b).subset hqEdge
  obtain ⟨rest, union, unitRest, other, sep⟩ := contact_edge_rest G point unit separated d
  let l := s / 2
  let r := (s + 1) / 2
  have hl : 0 < l := half_pos hs.1
  have hr : r < 1 := by dsimp [r]; linarith [hs.2]
  have hs' : s ∈ Ioo l r := ⟨by dsimp [l]; linarith [hs.1], by dsimp [r]; linarith [hs.2]⟩
  have hab : dist a b = 1 := unit d.adj
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
  let n := Complex.I * (b - a)
  have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero hne
  have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
  have stripIn (normal y : ℂ) (hN : normal ≠ 0) (hO : ⟪b - a, normal⟫_ℝ = 0)
      (near : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap a b s + t • normal ∈ connectedComponentIn drawingᶜ y) :
      ∃ δ > 0, (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • normal) ''
        (Icc l r ×ˢ Ioo 0 δ) ⊆ connectedComponentIn drawingᶜ y := by
    obtain ⟨δ, hδ, conn, free⟩ :=
      contact_edge_side_strip rest hab hN hO unitRest other sep hl (hs'.1.trans hs'.2).le hr
    rw [union] at free
    obtain ⟨ε, hε, near⟩ := near
    let t := min δ ε / 2
    have ht : 0 < t := half_pos (lt_min hδ hε)
    have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ ε]
    have htε : t < ε := by dsimp [t]; linarith [min_le_right δ ε]
    have sample := near t ⟨ht, htε⟩
    refine ⟨δ, hδ, ?_⟩
    rw [connectedComponentIn_eq sample]
    exact conn.isPreconnected.subset_connectedComponentIn
      ⟨(s, t), ⟨⟨hs'.1.le, hs'.2.le⟩, ⟨ht, htδ⟩⟩, rfl⟩ free
  have back : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ (anchor d.symm) := by
    have hr := side d.symm (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    change ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap b a (1 - s) + t • (-(Complex.I * (a - b))) ∈
        connectedComponentIn drawingᶜ (anchor d.symm) at hr
    rw [AffineMap.lineMap_apply_one_sub, show -(Complex.I * (a - b)) = n by dsimp [n]; ring] at hr
    exact hr
  obtain ⟨δ₁, hδ₁, strip₁⟩ := stripIn n (anchor d.symm) hn ortho back
  obtain ⟨δ₂, hδ₂, strip₂⟩ :=
    stripIn (-n) (anchor d) (neg_ne_zero.mpr hn)
      (by rw [inner_neg_right, ortho, neg_zero]) (side d s hs)
  have edgeIn : segment ℝ a b ⊆ drawing := by
    exact subset_union_left.trans union.subset
  rcases accumulating_component_is_edge_side hab hl.le hr.le hs' hδ₁ hδ₂ edgeIn hq
      strip₁ strip₂ with h | h
  · exact .inl h
  · exact .inr h

/-- Every complement component receives a dart's right-side label.
The two sides of the edge found in the boundary correspond to its
two orientations. -/
theorem contact_component_has_dart {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart)
    (anchor : G.Dart → ℂ) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    (∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d)) →
    ∀ x ∈ drawingᶜ, ∃ d : G.Dart,
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d) := by
  intro drawing side x hx
  obtain ⟨d, q, hq, hqEdge⟩ :=
    contact_component_closure_meets_edge_interior G point unit separated incident edge hx
  rcases contact_component_at_edge G point unit separated anchor side x d q hq hqEdge with h | h
  · exact ⟨d.symm, h⟩
  · exact ⟨d, h⟩

/-- The face walks of a finite unit-contact drawing surject onto its
complement components. No injectivity of this assignment is assumed. -/
theorem contact_face_components_surjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (anchor : G.Dart → ℂ),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, anchor d ∈ drawingᶜ) ∧
      (∀ d f, (faceSuccessor rotation).SameCycle d f →
        connectedComponentIn drawingᶜ (anchor d) = connectedComponentIn drawingᶜ (anchor f)) ∧
      (∀ x ∈ drawingᶜ, ∃ d, connectedComponentIn drawingᶜ x =
        connectedComponentIn drawingᶜ (anchor d)) := by
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    injective unit separated anchor (fun d => (ha d).2.2)
  exact ⟨rotation, anchor, orbit, (fun d => (ha d).1), same,
    contact_component_has_dart G point unit separated incident edge anchor (fun d => (ha d).2.2)⟩

#print axioms contact_face_components_surjective
#print axioms contact_component_has_dart
#print axioms accumulating_component_is_edge_side
#print axioms component_closure_meets_drawing_away
#print axioms contact_component_closure_meets_edge_interior

#print axioms contact_face_component_labels
#print axioms contact_graph_right_side_anchors
#print axioms contact_face_successor_preserves_component
#print axioms contact_corner_preserves_component

end Erdos99Local

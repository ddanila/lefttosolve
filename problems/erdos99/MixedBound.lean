import RotationEuler
import RegionCount
import VertexBoundary

namespace Erdos99Local

open SimpleGraph Set Metric
open scoped InnerProductSpace

/-- The non-strict contact and diameter bound with geometric equality
data. Every vertex on a region boundary starts a dart of that region,
and every non-exterior region at equality is a simple quadrilateral. -/
theorem contact_diameter_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (point : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u,
      dist (point u) (point w) ≤ dist (point v) (point w)) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
    (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
      ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
        (region : G.Dart → Set ℂ) (outer : Set ℂ),
        let f := faceSuccessor rotation
        (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
        outer ∈ componentFamily (contactDrawing G point)ᶜ ∧
        (∀ d, region d ∈ componentFamily (contactDrawing G point)ᶜ) ∧
        (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈ region d) ∧
        (∀ c ∈ componentFamily (contactDrawing G point)ᶜ, ∀ v, point v ∈ closure c →
          ∃ d, region d = c ∧ d.fst = v) ∧
        (∀ a : V, ∀ u : ℂ, u ≠ 0 → (∀ w, ⟪point w - point a, u⟫_ℝ ≤ 0) →
          ∃ d, region d = outer ∧ d.fst = a) ∧
        (∀ d : diameter.Dart, ∃ e, region e = outer ∧ e.fst = d.fst) ∧
        (∀ d e, region d = region e ↔ f.SameCycle d e) ∧
        (∀ d, region (f d) = region d) ∧
        (∀ d, segment ℝ (point d.fst) (point d.snd) ⊆ closure (region d)) ∧
        (∀ d, region d = outer → ∃ w, diameter.Adj d.fst w) ∧
        (∀ d e, region d = outer → region e = outer → d.fst = e.fst → d = e) ∧
        (∀ w : G.Dart → ℝ, (∀ d, w d.symm = -w d) →
          (∀ d, region d ≠ outer → w (f (f d)) = -w d) →
          ∃ P : V → ℝ, ∀ d : G.Dart, P d.fst - P d.snd = w d) ∧
        (∀ d, region d ≠ outer → f (f (f (f d))) = d ∧
          Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst])) := by
  classical
  have nontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have inj : Function.Injective point := by
    intro a b eq
    by_contra h
    have bad := separated h
    norm_num [eq] at bad
  have inc (v : V) : ∃ d : G.Dart, d.fst = v := by
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial v
    exact ⟨⟨(v,w), hw⟩, rfl⟩
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨edge, _⟩ := inc v
  let drawing := contactDrawing G point
  let C := ↥(componentFamily drawingᶜ)
  have fin : Finite C := finite_contact_components G point inj unit separated inc edge
  let ft : Fintype C := Fintype.ofFinite C
  have lower := contact_component_lower_bound G point conn unit separated
  change G.edgeFinset.card + 2 ≤ Fintype.card V + Nat.card C at lower
  rw [Nat.card_eq_fintype_card] at lower
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    inj unit separated anchor (fun d => (ha d).2.2)
  let region (d : G.Dart) : C :=
    ⟨connectedComponentIn drawingᶜ (anchor d), ⟨⟨anchor d, (ha d).1⟩, rfl⟩⟩
  have onto : Function.Surjective region := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨d, hd⟩ := contact_component_has_dart G point unit separated inc edge anchor
      (fun d => (ha d).2.2) x x.property
    exact ⟨d, Subtype.ext hd.symm⟩
  have step (d : G.Dart) : region (faceSuccessor rotation d) = region d :=
    Subtype.ext (same _ _ (Equiv.Perm.SameCycle.rfl.apply_left))
  have boundary (c : C) (a : V) (touch : point a ∈ closure c.val) :
      ∃ d, region d = c ∧ d.fst = a := by
    obtain ⟨_, ⟨x, rfl⟩⟩ := c
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial a
    obtain ⟨d, q, first, hc, hq⟩ := vertex_boundary_edge G point unit separated hw (x := x) touch
    rcases contact_component_at_edge G point unit separated anchor (fun d => (ha d).2.2)
        x d q hc hq with h | h
    · exact ⟨faceSuccessor rotation d.symm, (step _).trans (Subtype.ext h.symm),
        (faceSuccessor_fst rotation d.symm).trans first⟩
    · exact ⟨d, Subtype.ext h.symm, first⟩
  have hull : drawing ⊆ convexHull ℝ (range point) := by
    intro z hz
    obtain ⟨u,w,_,h⟩ := (mem_contactDrawing G point).mp hz
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ (range point) ⟨u,rfl⟩)
      (subset_convexHull ℝ (range point) ⟨w,rfl⟩) h
  obtain ⟨r, hr, hball⟩ := (finite_range point).isBounded.subset_ball_lt 0 0
  have inside : drawing ⊆ ball 0 r := hull.trans (convexHull_min hball (convex_ball _ _))
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  obtain ⟨z, hz⟩ := (isConnected_sphere rank (0 : ℂ) hr.le).nonempty
  have out : z ∈ drawingᶜ := fun h => (mem_ball.mp (inside h)).ne (mem_sphere.mp hz)
  let outer : C := ⟨connectedComponentIn drawingᶜ z, ⟨⟨z,out⟩,rfl⟩⟩
  have covers (d : diameter.Dart) : ∃ e, region e = outer ∧ e.fst = d.fst := by
    apply boundary
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial d.fst
    exact diameter_endpoint_in_exterior_closure rank hull inside hz
      ((mem_contactDrawing G point).mpr ⟨_,_,hw,left_mem_segment ℝ _ _⟩)
      (inj.ne d.adj.ne) (by rintro _ ⟨u,rfl⟩; exact maximal d.adj u)
  obtain ⟨bound, sharp⟩ := mixed_count_of_regions conn size free diameter matching rotation
    orbit region onto step lower outer covers
  refine ⟨bound, fun eq => ?_⟩
  obtain ⟨ends, unique, _, quad⟩ := sharp eq
  refine ⟨rotation, fun d => (region d).val, outer.val, orbit, outer.property,
    fun d => (region d).property, fun d => (ha d).2.2, ?_, ?_, ?_,
    fun d e => ⟨fun h => one_walk_per_region conn rotation orbit region onto step
      (fun a b hab => Subtype.ext (same a b hab)) lower d e (Subtype.ext h), same d e⟩,
    fun d => congrArg Subtype.val (step d),
    fun d => (ha d).2.1, ?_, ?_, ?_, ?_⟩
  · intro c hc a h
    obtain ⟨d, hd, he⟩ := boundary ⟨c,hc⟩ a h
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro a u ne support
    have ballA : point a ∈ ball 0 r := hball ⟨a,rfl⟩
    have all (y : ℂ) (hy : y ∈ drawing) : ⟪y - point a, u⟫_ℝ ≤ 0 := by
      obtain ⟨v,w,_,s,t,hs,ht,sum,eq⟩ := (mem_contactDrawing G point).mp hy
      rw [← eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [inner_sub_left, sub_nonpos] at support
      nlinarith [mul_le_mul_of_nonneg_left (support v) hs,
        mul_le_mul_of_nonneg_left (support w) ht, congrArg (· * ⟪point a,u⟫_ℝ) sum]
    have touch := supporting_point_in_exterior_closure rank inside hz ballA ne all
    obtain ⟨d,hd,he⟩ := boundary outer a touch
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro e
    obtain ⟨d, hd, he⟩ := covers e
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro d hd
    have h : d.fst ∈ (Finset.univ.filter (fun e => region e = outer)).image (fun e => e.fst) :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subtype.ext hd⟩, rfl⟩
    rw [ends] at h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact ⟨e.snd, he ▸ e.adj⟩
  · intro d e hd he h
    exact unique (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hd⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he⟩) h
  · intro w rev cancel
    exact integrate_dart_weight conn rotation orbit region onto step lower outer w rev
      (fun d hd => cancel d (fun h => hd (Subtype.ext h)))
  · intro d hd
    exact (quad d (fun h => hd (congrArg Subtype.val h))).2

#print axioms contact_diameter_bound

end Erdos99Local

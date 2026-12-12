import ClosingEdge

namespace Erdos99Local

open SimpleGraph Set Metric

/-- At every vertex in the closure of a region, that region also touches
the interior of an incident edge. A small circle meets the region and
an incident segment, so it must cross the region boundary. -/
theorem vertex_boundary_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (point : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    {v w : V} (adj : G.Adj v w) {x : ℂ}
    (touch : point v ∈ closure (connectedComponentIn (contactDrawing G point)ᶜ x)) :
    ∃ (d : G.Dart) (q : ℂ), d.fst = v ∧
      q ∈ closure (connectedComponentIn (contactDrawing G point)ᶜ x) ∧
      q ∈ openSegment ℝ (point d.fst) (point d.snd) := by
  classical
  let C := connectedComponentIn (contactDrawing G point)ᶜ x
  let p := point v
  have closed : IsClosed (contactDrawing G point) := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have outside : C ⊆ (contactDrawing G point)ᶜ := connectedComponentIn_subset _ _
  have mem : p ∈ contactDrawing G point :=
    (mem_contactDrawing G point).mpr ⟨v,w,adj,left_mem_segment ℝ _ _⟩
  obtain ⟨r, hr, rays⟩ := contact_drawing_local_rays (p := p) (contactEdgePairs G point)
    (by
      intro e he
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
      exact unit d.adj) (by
      intro e he ne
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
      exact separated (fun h => ne (congrArg point h)))
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.mp touch _
    (ball_mem_nhds p (lt_min hr (by norm_num : (0 : ℝ) < 1)))
  let ρ := dist y p
  have pos : 0 < ρ := dist_pos.mpr (fun h => outside hyC (h.symm ▸ mem))
  have small : ρ < min r 1 := hy
  have near := lt_min_iff.mp small
  have distance (u : V) (hu : G.Adj v u) (t : ℝ) (ht : 0 ≤ t) :
      dist (AffineMap.lineMap p (point u) t) p = t := by
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
      norm_smul, ← dist_eq_norm, _root_.dist_comm, show dist p (point u) = 1 from unit hu,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
  have hit : ∃ q ∈ sphere p ρ, q ∈ closure C ∧ q ∈ contactDrawing G point := by
    by_contra! no
    have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have circle := (isConnected_sphere rank p pos.le).isPreconnected
    have all := circle.subset_of_closure_inter_subset
      (show IsOpen C from closed.isOpen_compl.connectedComponentIn)
      ⟨y, mem_sphere.mpr rfl, hyC⟩ (by
        rintro q ⟨hc, hs⟩
        have hq : q ∈ (contactDrawing G point)ᶜ := no q hs hc
        obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hc _
          (connectedComponentIn_mem_nhds (closed.isOpen_compl.mem_nhds hq))
        unfold C
        rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hq)
    exact outside (all (mem_sphere.mpr (distance w adj ρ pos.le)))
      ((mem_contactDrawing G point).mpr ⟨v,w,adj,by
        rw [segment_eq_image_lineMap]
        exact ⟨ρ, ⟨pos.le,near.2.le⟩, rfl⟩⟩)
  obtain ⟨q, hq, hc, hd⟩ := hit
  have distq := mem_sphere.mp hq
  obtain ⟨e, he, t, ht, dir⟩ := (rays q (mem_ball.mpr (distq.trans_lt near.1))).mp
    (by obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hd; exact ⟨i, hi, h⟩)
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  have ray : ∃ u, G.Adj v u ∧ q = p + t • (point u - p) := by
    have inj : Function.Injective point := by
      intro a b eq
      by_contra h
      have bad := separated h
      norm_num [eq] at bad
    rcases dir with ⟨h, eq⟩ | ⟨h, eq⟩
    · exact ⟨d.snd, (inj (show point d.fst = point v from h)) ▸ d.adj, eq⟩
    · exact ⟨d.fst, (inj (show point d.snd = point v from h)) ▸ d.adj.symm, eq⟩
  obtain ⟨u, hu, eq⟩ := ray
  have line : AffineMap.lineMap p (point u) t = q := by
    rw [AffineMap.lineMap_apply_module', add_comm, ← eq]
  have tr := (distance u hu t ht).symm.trans (line ▸ distq : dist (AffineMap.lineMap p (point u) t) p = ρ)
  refine ⟨⟨(v,u),hu⟩, q, rfl, hc, ?_⟩
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, tr.symm ▸ (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨pos,near.2⟩), line⟩

#print axioms vertex_boundary_edge

end Erdos99Local

import AngularRotation
import FaceWalks
import LocalGeometry
import SectorOverlap

namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace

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
  have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
      ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
    exact ⟨f, hf⟩
  have one (d : G.Dart) :
      ∃ x ∈ drawingᶜ,
        segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ x) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈
              connectedComponentIn drawingᶜ x := by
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
    have hab : dist a b = 1 := unit d.adj
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
    have hn : -(Complex.I * (b - a)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hne)
    have ortho : ⟪b - a, -(Complex.I * (b - a))⟫_ℝ = 0 := by
      rw [inner_neg_right]
      exact neg_eq_zero.mpr (real_inner_I_smul_self ℂ (b - a))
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

#print axioms contact_face_component_labels
#print axioms contact_graph_right_side_anchors
#print axioms contact_face_successor_preserves_component
#print axioms contact_corner_preserves_component

end Erdos99Local

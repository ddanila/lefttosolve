import PolygonWinding

namespace Erdos99Local

open Set
open scoped InnerProductSpace

/-- The nonempty components of a set, represented by the sets themselves. -/
def componentFamily {X : Type*} [TopologicalSpace X] (U : Set X) : Set (Set X) :=
  range (fun x : U => connectedComponentIn U (x : X))

/-- If every old component still has a point after deletion, there
is a surjection from the new component family to the old one.
A split makes its cardinality strictly increase. -/
theorem component_count_increases {X : Type*} [TopologicalSpace X] {old new : Set X}
    (subsetOld : new ⊆ old) [Finite (componentFamily new)] [Finite (componentFamily old)]
    (survives : ∀ x ∈ old, ∃ y ∈ new, y ∈ connectedComponentIn old x)
    {x y : X} (hx : x ∈ new) (hy : y ∈ new)
    (same : connectedComponentIn old x = connectedComponentIn old y)
    (split : connectedComponentIn new x ≠ connectedComponentIn new y) :
    Nat.card (componentFamily old) < Nat.card (componentFamily new) := by
  classical
  let _ := Fintype.ofFinite (componentFamily old)
  let _ := Fintype.ofFinite (componentFamily new)
  let representative (c : componentFamily new) : new := Classical.choose c.property
  have represents (c : componentFamily new) :
      connectedComponentIn new (representative c : X) = c.val :=
    Classical.choose_spec c.property
  let project : componentFamily new → componentFamily old := fun c =>
    ⟨connectedComponentIn old (representative c : X),
      ⟨⟨representative c, subsetOld (representative c).property⟩, rfl⟩⟩
  let pack (z : X) (hz : z ∈ new) : componentFamily new :=
    ⟨connectedComponentIn new z, ⟨⟨z, hz⟩, rfl⟩⟩
  have projects (z : X) (hz : z ∈ new) :
      (project (pack z hz)).val = connectedComponentIn old z := by
    have sameNew : (representative (pack z hz) : X) ∈ connectedComponentIn new z := by
      change (representative (pack z hz) : X) ∈ (pack z hz).val
      rw [← represents (pack z hz)]
      exact mem_connectedComponentIn (representative (pack z hz)).property
    exact (connectedComponentIn_eq (connectedComponentIn_mono z subsetOld sameNew)).symm
  have onto : Function.Surjective project := by
    intro c
    obtain ⟨w, hw⟩ := c.property
    obtain ⟨z, hz, hzC⟩ := survives w w.property
    exact ⟨pack z hz, Subtype.ext ((projects z hz).trans ((connectedComponentIn_eq hzC).symm.trans hw))⟩
  have multiple : ¬ Function.Injective project := by
    intro oneToOne
    have h : project (pack x hx) = project (pack y hy) :=
      Subtype.ext ((projects x hx).trans (same.trans (projects y hy).symm))
    exact split (congrArg Subtype.val (oneToOne h))
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective project onto multiple

/-- Deleting a set with dense complement preserves a representative
of every component of an open set. -/
theorem open_components_survive_deletion {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {old removed : Set X} (hopen : IsOpen old)
    (dense : Dense removedᶜ) {x : X} (hx : x ∈ old) :
    ∃ y ∈ old ∩ removedᶜ, y ∈ connectedComponentIn old x := by
  obtain ⟨y, hyC, hy⟩ := dense.inter_open_nonempty (connectedComponentIn old x)
    hopen.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨y, ⟨connectedComponentIn_subset _ _ hyC, hy⟩, hyC⟩

/-- A nontrivial complex segment has dense complement. A normal ray
approaches any point of the segment through points off its line. -/
theorem dense_compl_complex_segment {a b : ℂ} (hab : a ≠ b) :
    Dense (segment ℝ a b)ᶜ := by
  intro z
  by_cases hz : z ∈ segment ℝ a b
  · let n := Complex.I * (b - a)
    have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hab.symm)
    have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
    have onLine (q : ℂ) (hq : q ∈ segment ℝ a b) : ⟪q - a, n⟫_ℝ = 0 := by
      obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hq
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
        real_inner_smul_left, ortho, mul_zero]
    let ray := fun t : ℝ => z + t • n
    have hc : Continuous ray := by dsimp [ray]; fun_prop
    have avoids : MapsTo ray (Ioi 0) (segment ℝ a b)ᶜ := by
      intro t ht hseg
      have zero := onLine _ hseg
      change ⟪z + t • n - a, n⟫_ℝ = 0 at zero
      rw [show z + t • n - a = (z - a) + t • n by abel,
        inner_add_left, onLine z hz, real_inner_smul_left, real_inner_self_eq_norm_sq,
        zero_add] at zero
      exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne' zero
    have zeroIn : (0 : ℝ) ∈ closure (Ioi 0) := by simp
    simpa [ray] using map_mem_closure hc zeroIn avoids
  · exact subset_closure hz

/-- Inserting a segment strictly increases the component count once
two surviving points of the same old component are separated. -/
theorem component_count_increases_after_segment {old : Set ℂ} {a b x y : ℂ}
    (hopen : IsOpen old) (hab : a ≠ b)
    [Finite (componentFamily old)] [Finite (componentFamily (old ∩ (segment ℝ a b)ᶜ))]
    (hx : x ∈ old ∩ (segment ℝ a b)ᶜ) (hy : y ∈ old ∩ (segment ℝ a b)ᶜ)
    (same : connectedComponentIn old x = connectedComponentIn old y)
    (split : connectedComponentIn (old ∩ (segment ℝ a b)ᶜ) x ≠
      connectedComponentIn (old ∩ (segment ℝ a b)ᶜ) y) :
    Nat.card (componentFamily old) < Nat.card (componentFamily (old ∩ (segment ℝ a b)ᶜ)) :=
  component_count_increases inter_subset_left
    (fun _ hx' => open_components_survive_deletion hopen (dense_compl_complex_segment hab) hx')
    hx hy same split

/-- An edge insertion raises the number of complement components
when the new edge completes a polygon cycle and an interior point
of that edge was previously free. -/
theorem polygon_edge_insertion_increases_components {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ} {old : Set ℂ}
    (hopen : IsOpen old) (hs : s ∈ Ioo (0 : ℝ) 1) (hab : point v ≠ point (next v))
    (hfree : AffineMap.lineMap (point v) (point (next v)) s ∈ old)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w)))
    (polygonRemoved : old ∩ (segment ℝ (point v) (point (next v)))ᶜ ⊆
      (⋃ w, segment ℝ (point w) (point (next w)))ᶜ)
    [Finite (componentFamily old)]
    [Finite (componentFamily (old ∩ (segment ℝ (point v) (point (next v)))ᶜ))] :
    Nat.card (componentFamily old) <
      Nat.card (componentFamily (old ∩ (segment ℝ (point v) (point (next v)))ᶜ)) := by
  let a := point v
  let b := point (next v)
  let new := old ∩ (segment ℝ a b)ᶜ
  let q := AffineMap.lineMap a b s
  let n := Complex.I * (b - a)
  let offset := fun t : ℝ => q + t • n
  have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hab.symm)
  have hc : Continuous offset := by dsimp [offset]; fun_prop
  have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
  have onLine (p : ℂ) (hp : p ∈ segment ℝ a b) : ⟪p - a, n⟫_ℝ = 0 := by
    obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hp
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
      real_inner_smul_left, ortho, mul_zero]
  have lineQ : ⟪q - a, n⟫_ℝ = 0 := onLine q
    (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)
  have avoids {t : ℝ} (ht : t ≠ 0) : offset t ∉ segment ℝ a b := by
    intro h
    have eq := onLine _ h
    change ⟪q + t • n - a, n⟫_ℝ = 0 at eq
    rw [show q + t • n - a = q - a + t • n by abel,
      inner_add_left, lineQ, real_inner_smul_left, real_inner_self_eq_norm_sq,
      zero_add] at eq
    exact (mul_ne_zero ht (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))) eq
  have openParam := hopen.preimage hc
  have zeroIn : (0 : ℝ) ∈ offset ⁻¹' old := by simpa [offset, q] using hfree
  obtain ⟨ε, hε, param⟩ := Metric.isOpen_iff.mp openParam 0 zeroIn
  have localOld (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : offset t ∈ old := by
    apply param
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ht
  let x := offset (ε / 2)
  let y := offset (-(ε / 2))
  have tx : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  have ty : -(ε / 2) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have hpos : MapsTo offset (Ioo 0 ε) new :=
    fun t ht => ⟨localOld t ⟨by linarith [ht.1], ht.2⟩, avoids ht.1.ne'⟩
  have hneg : MapsTo offset (Ioo (-ε) 0) new :=
    fun t ht => ⟨localOld t ⟨ht.1, by linarith [ht.2]⟩, avoids ht.2.ne⟩
  have linked : offset '' Ioo (-ε) ε ⊆ connectedComponentIn old x :=
    (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨by linarith, tx.2⟩) (image_subset_iff.mpr localOld)
  have same := connectedComponentIn_eq
    (linked (mem_image_of_mem offset ⟨ty.1, by linarith [ty.2]⟩))
  apply component_count_increases_after_segment hopen hab (hpos tx) (hneg ty) same
  intro eq
  have pos := (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem offset tx) hpos.image_subset
  have neg := (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem offset ty) hneg.image_subset
  rw [← eq] at neg
  exact polygon_edge_sides_separated point next v hab hs miss
    isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans polygonRemoved)
    hε ⟨fun _ ht => pos (mem_image_of_mem _ ht), fun _ ht => neg (mem_image_of_mem _ ht)⟩

#print axioms polygon_edge_insertion_increases_components
#print axioms component_count_increases_after_segment
#print axioms component_count_increases
#print axioms open_components_survive_deletion

end Erdos99Local

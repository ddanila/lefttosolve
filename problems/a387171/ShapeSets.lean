import RankLayout
import LayoutSymmetry

namespace A387171

open OMA.S_oeis_a387171

def axisOfEdges (s : Finset ℕ) (n : ℕ) (zero : 0 ∈ s) (last : n ∈ s)
    (bound : ∀ x ∈ s, x ≤ n) : Axis n (s.card-1) := by
  have positive : 0 < s.card := Finset.card_pos.mpr ⟨0, zero⟩
  let cut (i : ℕ) := if hi : i < s.card then ((rank s).symm ⟨i, hi⟩).val else n
  have atRank (x : s) : cut (rank s x).val = x.val := by
    simp [cut, (rank s x).isLt]
  refine ⟨cut, ?_, ?_, ?_⟩
  · let first := rank s ⟨0, zero⟩
    have finZero : first.val = 0 := by
      by_contra! nz
      let k : Fin s.card := ⟨0, positive⟩
      have lt : k < first := by change 0 < first.val; omega
      have impossible := (rank s).symm.strictMono lt
      have zeroVal : ((rank s).symm first).val = 0 := by simp [first]
      have nonneg : 0 ≤ ((rank s).symm k).val := Nat.zero_le _
      change ((rank s).symm k).val < ((rank s).symm first).val at impossible
      omega
    simpa [finZero, first] using atRank ⟨0, zero⟩
  · let endRank := rank s ⟨n, last⟩
    have atEnd : endRank.val = s.card-1 := by
      have le := Nat.le_sub_one_of_lt endRank.isLt
      by_contra! different
      have before := before_last_edge bound endRank (by omega)
      have endValue : ((rank s).symm endRank).val = n := by simp [endRank]
      omega
    have eq := atRank ⟨n, last⟩
    change cut endRank.val = n at eq
    rwa [atEnd] at eq
  · intro i j lt hj
    have hi' : i < s.card := by omega
    have hj' : j < s.card := by omega
    simp only [cut, dif_pos hi', dif_pos hj']
    exact (rank s).symm.strictMono (show (⟨i, hi'⟩ : Fin s.card) < ⟨j, hj'⟩ from lt)

@[simp] theorem axisOfEdges_apply_rank (s : Finset ℕ) (n : ℕ) (zero : 0 ∈ s)
    (last : n ∈ s) (bound : ∀ x ∈ s, x ≤ n) (edge : s) :
    (axisOfEdges s n zero last bound).cut (rank s edge).val = edge.val := by
  simp [axisOfEdges, (rank s edge).isLt]

theorem valid_shapes_are_stretched {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) :
    ∃ w h : ℕ, w ≤ 4 ∧ h ≤ 4 ∧ ∃ (xs : Axis n w) (ys : Axis n h) (layout : List Rectangle),
      layout ∈ compressedLayouts w h ∧
      shapeSet p = (layout.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  let xs := axisOfEdges (xEdges p) n (xEdges_zero hc) (Finset.mem_insert_self _ _)
    (fun _ => xEdges_le)
  let ys := axisOfEdges (yEdges p) n (yEdges_zero hc) (Finset.mem_insert_self _ _)
    (fun _ => yEdges_le)
  obtain ⟨layout, member, setEq⟩ := valid_tiling_in_layouts hf hc
  refine ⟨_, _, by have := xEdges_card p; omega, by have := yEdges_card p; omega,
    xs, ys, layout, member, ?_⟩
  have dimension (i : Fin 4) :
      (stretchRectangle xs ys (rankRectangle hf hc i)).dimensions = shape (p i) := by
    have hx (e : xEdges p) : xs.cut (rank (xEdges p) e).val = e.val :=
      axisOfEdges_apply_rank _ _ _ _ _ e
    have hy (e : yEdges p) : ys.cut (rank (yEdges p) e).val = e.val :=
      axisOfEdges_apply_rank _ _ _ _ _ e
    simp only [stretchRectangle, rankRectangle, Rectangle.dimensions]
    rw [hx, hx, hy, hy]
    change (min (right (p i)-left (p i)) (top (p i)-bottom (p i)),
      max (right (p i)-left (p i)) (top (p i)-bottom (p i))) = shape (p i)
    have dx : right (p i)-left (p i) = (p i).2.1.val+1 := by unfold right; omega
    have dy : top (p i)-bottom (p i) = (p i).2.2.val+1 := by unfold top; omega
    simp [shape, dx, dy]
  ext pair
  simp only [shapeSet, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨rankRectangle hf hc i, ?_, dimension i⟩
    rw [← List.mem_toFinset, setEq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rintro ⟨r, hr, eq⟩
    rw [← List.mem_toFinset, setEq] at hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i, (dimension i).symm.trans eq⟩

noncomputable def tilingShapeSets (n : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact (Finset.univ.filter fun p : Fin 4 → Placement n =>
    (∀ i, fits (p i)) ∧ (shapeSet p).card = 4 ∧
      ∀ c : Fin n × Fin n, (Finset.univ.filter fun i => covers (p i) c).card = 1
  ).image shapeSet

theorem a_eq_card (n : ℕ) : a n = (tilingShapeSets n).card := rfl

theorem mem_tilingShapeSets_iff {n : ℕ} {shapes : Finset (ℕ × ℕ)} :
    shapes ∈ tilingShapeSets n ↔ shapes.card = 4 ∧
      ∃ w h : ℕ, w ≤ 4 ∧ h ≤ 4 ∧ ∃ (xs : Axis n w) (ys : Axis n h) (layout : List Rectangle),
        layout ∈ compressedLayouts w h ∧
        shapes = (layout.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  classical
  simp only [tilingShapeSets, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hf, distinct, cover⟩, rfl⟩
    exact ⟨distinct, valid_shapes_are_stretched hf ((exactCover_iff_card p).mpr cover)⟩
  · rintro ⟨distinct, w, h, _, _, xs, ys, layout, member, eq⟩
    obtain ⟨p, hf, cover, hshape⟩ := stretch_placements xs ys member
    have same := hshape.trans eq.symm
    exact ⟨p, ⟨hf, same ▸ distinct, (exactCover_iff_card p).mp cover⟩, same⟩

theorem mem_tilingShapeSets_representatives {n : ℕ} {shapes : Finset (ℕ × ℕ)} :
    shapes ∈ tilingShapeSets n ↔ shapes.card = 4 ∧
      ∃ rep ∈ representatives, ∃ (xs : Axis n rep.1) (ys : Axis n rep.2.1),
        shapes = (rep.2.2.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  rw [mem_tilingShapeSets_iff]
  constructor
  · rintro ⟨card, w, h, wb, hb, xs, ys, layout, mem, eq⟩
    have wp : 0 < w := by
      by_contra! no
      have zero : w = 0 := by omega
      subst w
      simp [compressedLayouts, board, enumerate] at mem
    have hp : 0 < h := by
      by_contra! no
      have zero : h = 0 := by omega
      subst h
      have empty : board w 0 = [] := by simp [board, List.flatMap_eq_nil_iff]
      simp [compressedLayouts, empty, enumerate] at mem
    obtain ⟨rep, hrep, flipX, flipY, swap, hw, hh, same⟩ :=
      layout_represented w h wp hp wb hb mem
    subst w
    subst h
    obtain ⟨ax, ay, dims⟩ := variant_dimensions rep hrep flipX flipY swap xs ys
    refine ⟨card, rep, hrep, ax, ay, eq.trans (Eq.trans ?_ dims)⟩
    ext shape
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, ?_, rfl⟩
      rw [← List.mem_toFinset, same, List.mem_toFinset]
      exact hr
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, ?_, rfl⟩
      rw [← List.mem_toFinset, ← same, List.mem_toFinset]
      exact hr
  · rintro ⟨card, ⟨w, h, layout⟩, member, xs, ys, eq⟩
    have small : (w, h, layout) ∈ representatives → w ≤ 4 ∧ h ≤ 4 := by
      simp [representatives]
      grind
    obtain ⟨wb, hb⟩ := small member
    exact ⟨card, w, h, wb, hb, xs, ys, layout, representative_mem _ member, eq⟩

#print axioms mem_tilingShapeSets_representatives

end A387171

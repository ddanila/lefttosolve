import Reflection
import Geometry

open OMA.S_oeis_a389392

namespace A389392

def splitShapes (a b k l : ℕ) : Finset Shape :=
  {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)}

def fullShapes (n h k l t : ℕ) : Finset Shape :=
  {(n, t), (h + k, h), (k + l, k), (l + h, l)}

def SplitFamily (n : ℕ) (shapes : Finset Shape) : Prop :=
  ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
    shapes = splitShapes a b k l

def FullFamily (n : ℕ) (shapes : Finset Shape) : Prop :=
  ∃ h k l t : ℕ, 0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l) ∧
    shapes = fullShapes n h k l t

theorem families_disjoint {n : ℕ} {shapes : Finset Shape} :
    SplitFamily n shapes → ¬ FullFamily n shapes := by
  rintro ⟨a, b, k, l, ha, hb, hk, hl, hn, rfl⟩ ⟨h, i, j, t, _, _, _, _, _, he⟩
  have hm : (n, t) ∈ splitShapes a b k l := by rw [he]; simp [fullShapes]
  simp only [splitShapes, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  omega

private theorem shape_bounds {n : ℕ} {s : Shape} :
    s ∈ shapesUpTo n ↔ s.1 ≤ n ∧ 0 < s.2 ∧ s.2 < s.1 := by
  simp [shapesUpTo]
  omega

/-- The exact shape-set predicate in the counting problem is the disjoint
union of the two geometric families, restricted to four distinct shapes. -/
theorem mem_tiling_shapes_iff {n : ℕ} {shapes : Finset Shape} [DecidablePred (tiles n)] :
    shapes ∈ ((shapesUpTo n).powersetCard 4).filter (tiles n) ↔
      shapes.card = 4 ∧ (SplitFamily n shapes ∨ FullFamily n shapes) := by
  classical
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, htile⟩
    refine ⟨hcard, ?_⟩
    have hb s (hs : s ∈ shapes) := shape_bounds.mp (hsub hs)
    by_cases hfull : ∃ s ∈ shapes, s.1 = n
    · right
      obtain ⟨shape, turn, shift, himage, hin, hon⟩ := shape_set_indexed hcard htile
      have hmem j : shape j ∈ shapes := by
        rw [← himage]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨s, hs, hsn⟩ := hfull
      rw [← himage, Finset.mem_image] at hs
      obtain ⟨j, _, rfl⟩ := hs
      obtain ⟨h, k, l, t, hh, hk, hl, ht, hn, he⟩ :=
        full_side_shape_family (fun i => (hb _ (hmem i)).2) hin hon j hsn
      exact ⟨h, k, l, t, hh, hk, hl, ht, hn, himage.symm.trans he⟩
    · left
      have hshort s (hs : s ∈ shapes) : 0 < s.2 ∧ s.2 < s.1 ∧ s.1 < n :=
        ⟨(hb s hs).2.1, (hb s hs).2.2, lt_of_le_of_ne (hb s hs).1 (fun he => hfull ⟨s, hs, he⟩)⟩
      obtain ⟨tiling, hset⟩ := short_shape_set_corner_indexed hcard hshort htile
      obtain ⟨a, b, k, l, ha, hb, hk, hl, hn, he⟩ := tiling.split_family
      exact ⟨a, b, k, l, ha, hb, hk, hl, hn, hset.symm.trans he⟩
  · rintro ⟨hcard, ⟨a, b, k, l, ha, hb, hk, hl, hn, rfl⟩ | ⟨h, k, l, t, hh, hk, hl, ht, hn, rfl⟩⟩
    · refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro s hs
        simp only [splitShapes, Finset.mem_insert, Finset.mem_singleton] at hs
        apply shape_bounds.mpr
        rcases hs with rfl | rfl | rfl | rfl <;> dsimp <;> omega
      · subst n
        simpa only [splitShapes, Nat.add_assoc] using split_family_tiles ha hb hk hl
          (by simpa only [splitShapes, Nat.add_assoc] using hcard)
    · refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro s hs
        simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton] at hs
        apply shape_bounds.mpr
        rcases hs with rfl | rfl | rfl | rfl <;> dsimp <;> omega
      · subst n
        have he : fullShapes (t + (h + k + l)) h k l t =
            {(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} := by
          ext s
          simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [he] at hcard ⊢
        exact full_side_family_tiles hh hk hl ht hcard

noncomputable def splitShapeSets (n : ℕ) : Finset (Finset Shape) := by
  classical
  exact ((shapesUpTo n).powersetCard 4).filter (SplitFamily n)

noncomputable def fullShapeSets (n : ℕ) : Finset (Finset Shape) := by
  classical
  exact ((shapesUpTo n).powersetCard 4).filter (FullFamily n)

/-- The counts of the two families add because only the full-side family
contains a shape whose long base is the side of the board. -/
theorem count_by_family (n : ℕ) :
    a n = (splitShapeSets n).card + (fullShapeSets n).card := by
  classical
  have hu : ((shapesUpTo n).powersetCard 4).filter (tiles n) =
      splitShapeSets n ∪ fullShapeSets n := by
    ext shapes
    rw [mem_tiling_shapes_iff]
    simp only [splitShapeSets, fullShapeSets, Finset.mem_union, Finset.mem_filter,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hcard, hs | hf⟩
      · have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inl hs⟩
        exact Or.inl ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1), hs⟩
      · have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inr hf⟩
        exact Or.inr ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1), hf⟩
    · tauto
  have hd : Disjoint (splitShapeSets n) (fullShapeSets n) := by
    rw [Finset.disjoint_left]
    intro shapes hs hf
    exact families_disjoint (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hf).2
  rw [a, hu, Finset.card_union_of_disjoint hd]

end A389392

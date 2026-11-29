import ShapeFormulas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace A387171

def splitShapes (n h a p : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized a p) (normalized a (h-p)) (normalized n (n-h))
    (normalized (n-a) h)

structure SplitParameters (n : ℕ) where
  height : ℕ
  width : ℕ
  split : ℕ
  height_lt : height < n
  width_pos : 0 < width
  width_lt : width < n
  width_ne : width ≠ height
  split_pos : 0 < split
  split_less : split < height-split

def SplitParameters.shapes {n : ℕ} (t : SplitParameters n) : Finset (ℕ × ℕ) :=
  splitShapes n t.height t.width t.split

theorem split_canonical {n h a p : ℕ} (hn : h < n) (apos : 0 < a) (an : a < n)
    (unequal : a ≠ h) (ppos : 0 < p) (ph : p < h)
    (distinct : (splitShapes n h a p).card = 4) :
    ∃ t : SplitParameters n, t.shapes = splitShapes n h a p := by
  have notHalf := (split_distinct_iff n a h p apos an ppos ph hn unequal).mp distinct
  rcases lt_or_gt_of_ne notHalf with small | big
  · exact ⟨⟨h, a, p, hn, apos, an, unequal, ppos, small⟩, rfl⟩
  · have complement : h-(h-p) = p := by omega
    let t : SplitParameters n := ⟨h, a, h-p, hn, apos, an, unequal, by omega, by omega⟩
    refine ⟨t, ?_⟩
    change splitShapes n h a (h-p) = splitShapes n h a p
    rw [splitShapes, splitShapes, complement]
    ext shape
    simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem SplitParameters.card {n : ℕ} (t : SplitParameters n) : t.shapes.card = 4 := by
  have ph : t.split < t.height := by have := t.split_less; omega
  exact (split_distinct_iff n t.width t.height t.split t.width_pos t.width_lt t.split_pos
    ph t.height_lt t.width_ne).mpr (ne_of_lt t.split_less)

theorem SplitParameters.shapes_injective (n : ℕ) :
    Function.Injective (SplitParameters.shapes (n := n)) := by
  intro t u eq
  rcases t with ⟨h, a, p, hn, apos, an, ah, pp, ps⟩
  rcases u with ⟨k, b, q, kn, bpos, bn, bk, qp, qs⟩
  change splitShapes n h a p = splitShapes n k b q at eq
  have full : normalized n (n-h) ∈ splitShapes n k b q := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [splitShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at full
  have sameHeight : h = k := by rcases full with x | x | x | x <;> omega
  subst k
  have unsplit : normalized (n-a) h ∈ splitShapes n h b q := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [splitShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at unsplit
  have sameWidth : a = b := by rcases unsplit with x | x | x | x <;> omega
  subst b
  have small : normalized a p ∈ splitShapes n h a q := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [splitShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at small
  have sameSplit : p = q := by rcases small with x | x | x | x <;> omega
  subst q
  rfl

def parallelShapes (n h a b c : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized h a) (normalized h b) (normalized h c) (normalized n (n-h))

theorem SplitParameters.ne_parallel {n : ℕ} (t : SplitParameters n)
    (k a b c : ℕ) (kn : k < n) (an : a < n) (bn : b < n) (cn : c < n) :
    t.shapes ≠ parallelShapes n k a b c := by
  intro eq
  rcases t with ⟨h, w, p, hn, wp, wn, wh, pp, ps⟩
  change splitShapes n h w p = parallelShapes n k a b c at eq
  have full : normalized n (n-h) ∈ parallelShapes n k a b c := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [parallelShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at full
  have sameHeight : k = h := by rcases full with x | x | x | x <;> omega
  subst k
  have split : normalized w p ∈ parallelShapes n h a b c := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [parallelShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at split
  rcases split with x | x | x | x <;> omega

def splitWidths (n h : ℕ) : Finset ℕ := (Finset.Ioo 0 n).erase h

def splitHeights (h : ℕ) : Finset ℕ := Finset.Icc 1 ((h-1)/2)

theorem mem_splitWidths (n h a : ℕ) :
    a ∈ splitWidths n h ↔ a ≠ h ∧ 0 < a ∧ a < n := by
  simp [splitWidths]

theorem mem_splitHeights (h p : ℕ) :
    p ∈ splitHeights h ↔ 0 < p ∧ p < h-p := by
  simp only [splitHeights, Finset.mem_Icc]
  omega

theorem card_splitWidths (n h : ℕ) (hp : 0 < h) (hn : h < n) :
    (splitWidths n h).card = n-2 := by
  unfold splitWidths
  rw [Finset.card_erase_of_mem (Finset.mem_Ioo.mpr ⟨hp, hn⟩), Nat.card_Ioo]
  omega

theorem card_splitHeights (h : ℕ) :
    (splitHeights h).card = (h-1)/2 := by
  simp [splitHeights, Nat.card_Icc]

def splitParameterIndices (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.Ioo 0 n).sigma fun h => splitWidths n h ×ˢ splitHeights h

def splitFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (splitParameterIndices n).image fun t => splitShapes n t.1 t.2.1 t.2.2

theorem split_index_valid (n : ℕ) (idx : Σ _ : ℕ, ℕ × ℕ)
    (mem : idx ∈ splitParameterIndices n) :
    ∃ p : SplitParameters n, p.height = idx.1 ∧ p.width = idx.2.1 ∧ p.split = idx.2.2 := by
  obtain ⟨hh, fiber⟩ := Finset.mem_sigma.mp mem
  obtain ⟨aw, pp⟩ := Finset.mem_product.mp fiber
  obtain ⟨different, apos, an⟩ := (mem_splitWidths _ _ _).mp aw
  obtain ⟨ppos, small⟩ := (mem_splitHeights _ _).mp pp
  exact ⟨⟨idx.1, idx.2.1, idx.2.2, (Finset.mem_Ioo.mp hh).2,
    apos, an, different, ppos, small⟩, rfl, rfl, rfl⟩

theorem mem_splitFamily {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ splitFamily n ↔ ∃ p : SplitParameters n, p.shapes = s := by
  rw [splitFamily, Finset.mem_image]
  constructor
  · rintro ⟨idx, mem, rfl⟩
    obtain ⟨p, hh, aw, pp⟩ := split_index_valid n idx mem
    exact ⟨p, by simp [SplitParameters.shapes, hh, aw, pp]⟩
  · rintro ⟨p, rfl⟩
    refine ⟨⟨p.height, p.width, p.split⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · have pos := p.split_pos
      have less := p.split_less
      have heightPos : 0 < p.height := by omega
      exact Finset.mem_Ioo.mpr ⟨heightPos, p.height_lt⟩
    · exact Finset.mem_product.mpr ⟨(mem_splitWidths _ _ _).mpr
        ⟨p.width_ne, p.width_pos, p.width_lt⟩,
        (mem_splitHeights _ _).mpr ⟨p.split_pos, p.split_less⟩⟩

theorem card_splitFamily (n : ℕ) :
    (splitFamily n).card = (n-2) * ∑ h ∈ Finset.Ioo 0 n, (h-1)/2 := by
  have noDuplicates :
      Set.InjOn (fun t => splitShapes n t.1 t.2.1 t.2.2) (splitParameterIndices n : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    intro idx hi jdx hj eq
    obtain ⟨p, ph, pw, ps⟩ := split_index_valid n idx hi
    obtain ⟨q, qh, qw, qs⟩ := split_index_valid n jdx hj
    have same : p = q := SplitParameters.shapes_injective n (by simpa [SplitParameters.shapes,
      ph, pw, ps, qh, qw, qs] using eq)
    subst q
    rcases idx with ⟨i, a, b⟩
    rcases jdx with ⟨j, c, d⟩
    simp only at ph pw ps qh qw qs
    rw [← ph, ← pw, ← ps, ← qh, ← qw, ← qs]
  unfold splitFamily
  rw [Finset.card_image_iff.mpr noDuplicates, splitParameterIndices, Finset.card_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h mem
  obtain ⟨hp, hn⟩ := Finset.mem_Ioo.mp mem
  rw [Finset.card_product, card_splitWidths n h hp hn, card_splitHeights]

theorem splitFamily_subset (n : ℕ) : splitFamily n ⊆ tilingShapeSets n := by
  intro shapes mem
  obtain ⟨p, rfl⟩ := mem_splitFamily.mp mem
  rw [mem_tilingShapeSets_raw]
  have small := p.split_less
  refine ⟨p.card, Or.inr (Or.inr (Or.inl ?_))⟩
  exact ⟨p.width, p.split, p.height, p.width_pos, p.width_lt, p.split_pos,
    by omega, p.height_lt, rfl⟩

theorem splitFamily_of_raw {n h a p : ℕ} (hn : h < n) (apos : 0 < a) (an : a < n)
    (ppos : 0 < p) (ph : p < h) (distinct : (splitShapes n h a p).card = 4) :
    splitShapes n h a p ∈ splitFamily n ∨
      splitShapes n h a p = parallelShapes n h p (h-p) (n-h) := by
  by_cases eq : a = h
  · subst a
    exact Or.inr ((split_equal_height_is_parallel n h p).trans (by
      rw [parallelShapes, normalized_comm n (n-h)]))
  · exact Or.inl (mem_splitFamily.mpr (split_canonical hn apos an eq ppos ph distinct))

def splitHeightSum (n : ℕ) : ℕ := ∑ h ∈ Finset.Ioo 0 n, (h-1)/2

theorem splitHeightSum_succ (n : ℕ) (positive : 0 < n) :
    splitHeightSum (n+1) = splitHeightSum n + (n-1)/2 := by
  have insertLast : Finset.Ioo 0 (n+1) = insert n (Finset.Ioo 0 n) := by
    ext h
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  unfold splitHeightSum
  rw [insertLast, Finset.sum_insert (by simp)]
  omega

theorem splitHeightSum_parity (t : ℕ) :
    splitHeightSum (2*t+1) = t*(t-1) ∧ splitHeightSum (2*t+2) = t^2 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have oddStep := splitHeightSum_succ (2*t+2) (by omega)
    have evenStep := splitHeightSum_succ (2*t+3) (by omega)
    have d1 : (2*t+2-1)/2 = t := by omega
    have d2 : (2*t+3-1)/2 = t+1 := by omega
    rw [ih.2, d1] at oddStep
    rw [oddStep, d2] at evenStep
    have a : 2*(t+1)+1 = 2*t+3 := by omega
    have b : 2*(t+1)+2 = 2*t+3+1 := by omega
    constructor
    · rw [a, ← show 2*t+2+1 = 2*t+3 by omega, oddStep, Nat.add_sub_cancel]
      ring
    · rw [b, evenStep]
      ring

#print axioms SplitParameters.shapes_injective
#print axioms SplitParameters.ne_parallel
#print axioms card_splitFamily
#print axioms splitFamily_of_raw

end A387171

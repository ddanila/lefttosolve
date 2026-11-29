import PartitionGaps
import CanonicalTwoFull
import CanonicalColumns
import Mathlib.Data.Nat.Choose.Cast

namespace A387171

open OMA.S_oeis_a387171

private theorem normalized_full (n p : ℕ) (pn : p ≤ n) : (normalized n p).2 = n :=
  max_eq_left pn

private theorem normalized_nonfull {n p q : ℕ} (pn : p < n) (qn : q < n) :
    (normalized p q).2 ≠ n :=
  (max_lt pn qn).ne

theorem stripFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)} (mem : s ∈ stripFamily n) :
    fullSideCount n s = 4 := by
  obtain ⟨parts, hm, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨bound, size, _⟩ := (mem_distinctParts n 4 parts).mp hm
  have all : (parts.image (normalized n)).filter (fun r => r.2 = n) = parts.image (normalized n) := by
    ext r
    simp only [Finset.mem_filter, and_iff_left_iff_imp, Finset.mem_image]
    rintro ⟨p, hp, rfl⟩
    exact normalized_full n p (bound p hp).2
  rw [fullSideCount, all, Finset.card_image_of_injective _ (normalized_fixed_injective n), size]

theorem parallelFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ parallelFamily n) : fullSideCount n s = 1 := by
  obtain ⟨⟨h, parts⟩, product, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨hm, pm⟩ : h ∈ Finset.Ioo 0 n ∧ parts ∈ distinctParts n 3 := Finset.mem_product.mp product
  have hn := (Finset.mem_Ioo.mp hm).2
  change ((parallelFromParts n h parts).filter (fun r => r.2 = n)).card = 1
  have singleton : (parallelFromParts n h parts).filter (fun r => r.2 = n) =
      {normalized n (n-h)} := by
    ext r
    simp only [parallelFromParts, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨p, hp, rfl⟩, full⟩
      · rfl
      · exact (normalized_nonfull hn (distinctParts_lt (by decide) parts pm hp) full).elim
    · rintro rfl
      exact ⟨Or.inl rfl, normalized_full n (n-h) (Nat.sub_le ..)⟩
  rw [singleton, Finset.card_singleton]

theorem splitFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ splitFamily n) : fullSideCount n s = 1 := by
  obtain ⟨⟨h,a,p,hn,ap,an,ah,pp,ps⟩, rfl⟩ := mem_splitFamily.mp mem
  have pn : p < n := by omega
  have subn : h-p < n := by omega
  have other : n-a < n := by omega
  change ((splitShapes n h a p).filter (fun r => r.2 = n)).card = 1
  have singleton : (splitShapes n h a p).filter (fun r => r.2 = n) = {normalized n (n-h)} := by
    ext r
    simp only [splitShapes, fourShapes, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, full⟩
      · exact (normalized_nonfull an pn full).elim
      · exact (normalized_nonfull an subn full).elim
      · rfl
      · exact (normalized_nonfull other hn full).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), normalized_full n (n-h) (Nat.sub_le ..)⟩
  rw [singleton, Finset.card_singleton]

theorem columnFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ columnFamily n) : fullSideCount n s = 0 := by
  obtain ⟨⟨a,p,q,ap,as,pp,ps,qp,qs,_,_⟩, rfl⟩ := mem_columnFamily.mp mem
  have an : a < n := by omega
  have bn : n-a < n := by omega
  have pn : p < n := by omega
  have qn : q < n := by omega
  have pn' : n-p < n := by omega
  have qn' : n-q < n := by omega
  change ((columnShapes n a p q).filter (fun r => r.2 = n)).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  simp only [columnShapes, fourShapes, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ⟨rfl | rfl | rfl | rfl, full⟩
  · exact normalized_nonfull an pn full
  · exact normalized_nonfull an pn' full
  · exact normalized_nonfull bn qn full
  · exact normalized_nonfull bn qn' full

theorem twoFullFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ twoFullFamily n) : fullSideCount n s = 2 := by
  obtain ⟨p, rfl⟩ := mem_twoFullFamily.mp mem
  exact p.fullSideCount

def allFamilies (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  stripFamily n ∪ parallelFamily n ∪ splitFamily n ∪ twoFullFamily n ∪ columnFamily n

theorem tilingShapeSets_eq (n : ℕ) : tilingShapeSets n = allFamilies n := by
  ext s
  constructor
  · intro mem
    obtain ⟨distinct, raw⟩ := mem_tilingShapeSets_raw.mp mem
    simp only [allFamilies, Finset.mem_union]
    rcases raw with strips | parallel | split | columns | two
    · obtain ⟨a,b,c,ap,ab,bc,cn,rfl⟩ := strips
      exact Or.inl (Or.inl (Or.inl (Or.inl (four_strips_raw ap ab bc cn distinct))))
    · obtain ⟨h,p,q,hp,hn,pp,pq,qn,rfl⟩ := parallel
      rw [normalized_comm (n-h) n] at distinct ⊢
      exact Or.inl (Or.inl (Or.inl (Or.inr (parallel_raw hp hn pp pq qn distinct))))
    · obtain ⟨a,p,h,ap,an,pp,ph,hn,rfl⟩ := split
      change (splitShapes n h a p).card = 4 at distinct
      rcases splitFamily_of_raw hn ap an pp ph distinct with member | eq
      · exact Or.inl (Or.inl (Or.inr member))
      · have card := distinct
        rw [eq] at card
        have parallelMem := parallel_raw (by omega : 0 < h) hn pp ph hn card
        have shapes : parallelShapes n h p (h-p) (n-h) ∈ parallelFamily n := parallelMem
        have member : splitShapes n h a p ∈ parallelFamily n := eq ▸ shapes
        exact Or.inl (Or.inl (Or.inl (Or.inr member)))
    · obtain ⟨a,p,q,ap,an,pp,pq,qn,rfl⟩ := columns
      exact Or.inr (mem_columnFamily.mpr (columns_canonical ap an pp (pq.trans_lt qn)
        (pp.trans_le pq) qn distinct))
    · obtain ⟨a,b,p,ap,ab,bn,pp,pn,rfl⟩ := two
      exact Or.inl (Or.inr (mem_twoFullFamily.mpr (twoFull_canonical ap ab bn pp pn distinct)))
  · simp only [allFamilies, Finset.mem_union]
    rintro ((((a | b) | c) | d) | e)
    · exact stripFamily_subset n a
    · exact parallelFamily_subset n b
    · exact splitFamily_subset n c
    · exact twoFullFamily_subset n d
    · exact columnFamily_subset n e

private theorem fullSideCount_disjoint {n i j : ℕ}
    (A B : Finset (Finset (ℕ × ℕ)))
    (a : ∀ s ∈ A, fullSideCount n s = i) (b : ∀ s ∈ B, fullSideCount n s = j)
    (different : i ≠ j) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro s ha hb
  exact different ((a s ha).symm.trans (b s hb))

theorem a_eq_family_counts (n : ℕ) :
    a n = (stripFamily n).card + (parallelFamily n).card + (splitFamily n).card +
      (twoFullFamily n).card + (columnFamily n).card := by
  have stripTag (s) (mem : s ∈ stripFamily n) := stripFamily_fullSideCount mem
  have parallelTag (s) (mem : s ∈ parallelFamily n) := parallelFamily_fullSideCount mem
  have splitTag (s) (mem : s ∈ splitFamily n) := splitFamily_fullSideCount mem
  have twoTag (s) (mem : s ∈ twoFullFamily n) := twoFullFamily_fullSideCount mem
  have columnTag (s) (mem : s ∈ columnFamily n) := columnFamily_fullSideCount mem
  have sp := fullSideCount_disjoint _ _ stripTag parallelTag (by decide)
  have ss : Disjoint (stripFamily n ∪ parallelFamily n) (splitFamily n) :=
    Finset.disjoint_union_left.mpr
      ⟨fullSideCount_disjoint _ _ stripTag splitTag (by decide),
        (splitParallel_disjoint n).symm⟩
  have st : Disjoint (stripFamily n ∪ parallelFamily n ∪ splitFamily n) (twoFullFamily n) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨fullSideCount_disjoint _ _ stripTag twoTag (by decide),
      fullSideCount_disjoint _ _ parallelTag twoTag (by decide)⟩,
      fullSideCount_disjoint _ _ splitTag twoTag (by decide)⟩
  have sc : Disjoint (stripFamily n ∪ parallelFamily n ∪ splitFamily n ∪ twoFullFamily n)
      (columnFamily n) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨⟨fullSideCount_disjoint _ _ stripTag columnTag (by decide),
      fullSideCount_disjoint _ _ parallelTag columnTag (by decide)⟩,
      fullSideCount_disjoint _ _ splitTag columnTag (by decide)⟩,
      fullSideCount_disjoint _ _ twoTag columnTag (by decide)⟩
  rw [a_eq_card, tilingShapeSets_eq, allFamilies, Finset.card_union_of_disjoint sc,
    Finset.card_union_of_disjoint st, Finset.card_union_of_disjoint ss,
    Finset.card_union_of_disjoint sp]

theorem a_eq_gap_counts (n : ℕ) :
    a n = (gaps4 n).card + (n-1)*(gaps3 n).card +
      (n-2)*(∑ h ∈ Finset.Ioo 0 n, (h-1)/2) +
      (fullWidthPairs n).card*((n-1)/2) + (columnFamily n).card := by
  rw [a_eq_family_counts, card_stripFamily, card_distinctParts4, card_parallelFamily,
    card_distinctParts3, card_splitFamily, card_twoFullFamily]

def splitContribution (n : ℕ) : ℕ :=
  (splitFamily n).card + (twoFullFamily n).card + (columnFamily n).card

theorem splitContribution_even (t : ℕ) :
    (splitContribution (2*t+2) : ℚ) = 4*(t : ℚ)^3-t := by
  by_cases h : t = 0
  · subst t
    decide +kernel
  have half : (2*t+2-1)/2 = t := by omega
  have even : 0 < 2*t+2 ∧ (2*t+2)%2 = 0 := ⟨by omega, by omega⟩
  have prev : (2*t+2)-2 = 2*t := by omega
  have square : t*t-t = t*(t-1) := by rw [Nat.mul_sub, Nat.mul_one]
  unfold splitContribution
  rw [card_splitFamily, (card_twoFullFamily_parity t).2, card_columnFamily, half]
  dsimp only
  rw [if_pos even, prev, square]
  change ((2*t*splitHeightSum (2*t+2) + t^3 +
    (t*(t*(t-1)) + t.choose 2 + t.choose 2) : ℕ) : ℚ) = _
  rw [(splitHeightSum_parity t).2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_choose_two]
  ring

theorem splitContribution_odd (t : ℕ) :
    (splitContribution (2*t+1) : ℚ) = 4*(t : ℚ)^3-9/2*(t : ℚ)^2+(t : ℚ)/2 := by
  by_cases h : t = 0
  · subst t
    decide +kernel
  have half : (2*t+1-1)/2 = t := by omega
  have odd : ¬ (0 < 2*t+1 ∧ (2*t+1)%2 = 0) := by omega
  have prev : (2*t+1)-2 = 2*t-1 := by omega
  have square : t*t-t = t*(t-1) := by rw [Nat.mul_sub, Nat.mul_one]
  unfold splitContribution
  rw [card_splitFamily, (card_twoFullFamily_parity t).1, card_columnFamily, half]
  dsimp only
  rw [if_neg odd, prev, square]
  change (((2*t-1)*splitHeightSum (2*t+1) + t^2*(t-1) +
    (t*(t*(t-1)) + t.choose 2 + 0) : ℕ) : ℚ) = _
  rw [(splitHeightSum_parity t).1]
  push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 1 ≤ 2*t),
    Nat.cast_choose_two]
  ring

#print axioms a_eq_gap_counts
#print axioms splitContribution_even
#print axioms splitContribution_odd

end A387171

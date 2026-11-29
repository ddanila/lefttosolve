import CanonicalSplit
import Mathlib.Data.Finset.Prod

namespace A387171

def columnShapes (n a p q : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized a p) (normalized a (n-p))
    (normalized (n-a) q) (normalized (n-a) (n-q))

structure ColumnParameters (n : ℕ) where
  width : ℕ
  leftSplit : ℕ
  rightSplit : ℕ
  width_pos : 0 < width
  width_small : width ≤ n-width
  left_pos : 0 < leftSplit
  left_small : leftSplit < n-leftSplit
  right_pos : 0 < rightSplit
  right_small : rightSplit < n-rightSplit
  balanced_order : width = n-width → leftSplit < rightSplit
  common_order : leftSplit = rightSplit → width < leftSplit

def ColumnParameters.shapes {n : ℕ} (p : ColumnParameters n) : Finset (ℕ × ℕ) :=
  columnShapes n p.width p.leftSplit p.rightSplit

theorem ColumnParameters.card {n : ℕ} (t : ColumnParameters n) : t.shapes.card = 4 := by
  rcases t with ⟨a, p, q, ap, as, pp, ps, qp, qs, balanced, common⟩
  change (columnShapes n a p q).card = 4
  simp only [columnShapes, fourShapes_card, ne_eq, normalized_eq_iff]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem small_splits_recovered {n a p q b u v : ℕ}
    (as : a ≤ n-a) (bs : b ≤ n-b)
    (ps : p < n-p) (qs : q < n-q)
    (missing : a ≠ b) (eq : columnShapes n a p q = columnShapes n b u v) :
    p = b ∧ q = b := by
  have leftMem : normalized a p ∈ columnShapes n b u v := by
    rw [← eq]
    simp [columnShapes, fourShapes]
  have rightMem : normalized (n-a) q ∈ columnShapes n b u v := by
    rw [← eq]
    simp [columnShapes, fourShapes]
  simp only [columnShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at leftMem rightMem
  constructor
  · rcases leftMem with x | x | x | x <;> omega
  · rcases rightMem with x | x | x | x <;> omega

theorem ColumnParameters.shapes_injective (n : ℕ) :
    Function.Injective (ColumnParameters.shapes (n := n)) := by
  intro t s eq
  rcases t with ⟨a, p, q, ap, as, pp, ps, qp, qs, balanced, common⟩
  rcases s with ⟨b, u, v, bp, bs, up, us, vp, vs, balanced', common'⟩
  change columnShapes n a p q = columnShapes n b u v at eq
  have sameWidth : a = b := by
    by_contra diff
    obtain ⟨pb, qb⟩ := small_splits_recovered as bs ps qs diff eq
    obtain ⟨ua, va⟩ := small_splits_recovered bs as us vs (Ne.symm diff) eq.symm
    have ab := common (pb.trans qb.symm)
    have ba := common' (ua.trans va.symm)
    omega
  subst b
  have existsMatch (z : ℕ) (h : normalized a z ∈ columnShapes n a p q) :
      normalized a z ∈ columnShapes n a u v := eq ▸ h
  have first : normalized a p ∈ columnShapes n a u v := existsMatch p (by simp [columnShapes, fourShapes])
  have second : normalized (n-a) q ∈ columnShapes n a u v := by
    rw [← eq]
    simp [columnShapes, fourShapes]
  simp only [columnShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at first second
  by_cases balancedWidth : a = n-a
  · have pq := balanced balancedWidth
    have uv := balanced' balancedWidth
    have pMatch : p = u ∨ p = v := by rcases first with x | x | x | x <;> omega
    have qMatch : q = u ∨ q = v := by rcases second with x | x | x | x <;> omega
    have pu : p = u := by omega
    have qv : q = v := by omega
    subst u
    subst v
    rfl
  · have pu : p = u := by rcases first with x | x | x | x <;> omega
    subst u
    have qv : q = v := by rcases second with x | x | x | x <;> omega
    subst v
    rfl

theorem columnShapes_swap {n a : ℕ} (an : a ≤ n) (p q : ℕ) :
    columnShapes n (n-a) q p = columnShapes n a p q := by
  have back : n-(n-a) = a := by omega
  simp only [columnShapes, back]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem columnShapes_flip_left {n p : ℕ} (pn : p ≤ n) (a q : ℕ) :
    columnShapes n a (n-p) q = columnShapes n a p q := by
  have back : n-(n-p) = p := by omega
  simp only [columnShapes, back]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem columnShapes_flip_right {n q : ℕ} (qn : q ≤ n) (a p : ℕ) :
    columnShapes n a p (n-q) = columnShapes n a p q := by
  have back : n-(n-q) = q := by omega
  simp only [columnShapes, back]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem columnShapes_transpose (n a p : ℕ) :
    columnShapes n a p p = columnShapes n p a a := by
  simp only [columnShapes]
  rw [normalized_comm p a, normalized_comm p (n-a), normalized_comm (n-p) a,
    normalized_comm (n-p) (n-a)]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem columns_order_splits {n a p q : ℕ}
    (ap : 0 < a) (as : a ≤ n-a) (pp : 0 < p) (ps : p < n-p)
    (qp : 0 < q) (qs : q < n-q)
    (distinct : (columnShapes n a p q).card = 4) :
    ∃ t : ColumnParameters n, t.shapes = columnShapes n a p q := by
  have all := (fourShapes_card _ _ _ _).mp distinct
  by_cases equal : p = q
  · subst q
    have unbalanced : a ≠ n-a := by
      intro h
      exact all.2.1 (congrArg (fun x => normalized x p) h)
    have asymmetric : a ≠ p := by
      intro h
      subst a
      exact all.2.2.2.1 (normalized_comm p (n-p))
    rcases lt_or_gt_of_ne asymmetric with small | big
    · exact ⟨⟨a, p, p, ap, as, pp, ps, pp, ps, fun h => (unbalanced h).elim,
        fun _ => small⟩, rfl⟩
    · let t : ColumnParameters n := ⟨p, a, a, pp, ps.le, ap, by omega, ap, by omega,
        fun h => (ps.ne h).elim, fun _ => big⟩
      exact ⟨t, (columnShapes_transpose n a p).symm⟩
  · by_cases balance : a = n-a
    · rcases lt_or_gt_of_ne equal with ordered | reversed
      · exact ⟨⟨a, p, q, ap, as, pp, ps, qp, qs, fun _ => ordered,
          fun h => (equal h).elim⟩, rfl⟩
      · let t : ColumnParameters n := ⟨a, q, p, ap, as, qp, qs, pp, ps,
          fun _ => reversed, fun h => (equal h.symm).elim⟩
        refine ⟨t, ?_⟩
        change columnShapes n a q p = _
        conv_lhs => rw [balance]
        exact columnShapes_swap (by omega : a ≤ n) p q
    · exact ⟨⟨a, p, q, ap, as, pp, ps, qp, qs, fun h => (balance h).elim,
        fun h => (equal h).elim⟩, rfl⟩

theorem columns_canonical {n a p q : ℕ}
    (ap : 0 < a) (an : a < n) (pp : 0 < p) (pn : p < n)
    (qp : 0 < q) (qn : q < n) (distinct : (columnShapes n a p q).card = 4) :
    ∃ t : ColumnParameters n, t.shapes = columnShapes n a p q := by
  have all := (fourShapes_card _ _ _ _).mp distinct
  have pNe : p ≠ n-p := fun h => all.1 (congrArg (normalized a) h)
  have qNe : q ≠ n-q := fun h => all.2.2.2.2.2 (congrArg (normalized (n-a)) h)
  let ps := min p (n-p)
  let qs := min q (n-q)
  have hp : 0 < ps ∧ ps < n-ps := by
    rcases le_total p (n-p) with le | le
    · simp [ps, min_eq_left le]; omega
    · simp [ps, min_eq_right le]; omega
  have hq : 0 < qs ∧ qs < n-qs := by
    rcases le_total q (n-q) with le | le
    · simp [qs, min_eq_left le]; omega
    · simp [qs, min_eq_right le]; omega
  have eq : columnShapes n a ps qs = columnShapes n a p q := by
    calc
      _ = columnShapes n a p qs := by
        rcases le_total p (n-p) with le | le
        · simp [ps, min_eq_left le]
        · simpa [ps, min_eq_right le] using columnShapes_flip_left pn.le a qs
      _ = _ := by
        rcases le_total q (n-q) with le | le
        · simp [qs, min_eq_left le]
        · simpa [qs, min_eq_right le] using columnShapes_flip_right qn.le a p
  by_cases w : a ≤ n-a
  · obtain ⟨t, ht⟩ := columns_order_splits ap w hp.1 hp.2 hq.1 hq.2 (eq ▸ distinct)
    exact ⟨t, ht.trans eq⟩
  · have swapped := columnShapes_swap an.le ps qs
    have valid : (columnShapes n (n-a) qs ps).card = 4 := by rw [swapped, eq]; exact distinct
    obtain ⟨t, ht⟩ := columns_order_splits (by omega : 0 < n-a) (by omega)
      hq.1 hq.2 hp.1 hp.2 valid
    exact ⟨t, ht.trans (swapped.trans eq)⟩

def orderedSplits (n : ℕ) : Finset (ℕ × ℕ) :=
  (splitHeights n ×ˢ splitHeights n).filter fun x => x.1 < x.2

def columnsDifferent (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  splitHeights n ×ˢ (splitHeights n).offDiag

def columnsCommon (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedSplits n).image fun (a, p) => (a, p, p)

def columnsBalanced (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 0 < n ∧ n % 2 = 0 then (orderedSplits n).image fun pq => (n/2, pq) else ∅

def columnIndices (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  columnsDifferent n ∪ columnsCommon n ∪ columnsBalanced n

theorem mem_columnsDifferent (n a p q : ℕ) :
    (a,p,q) ∈ columnsDifferent n ↔
      a ∈ splitHeights n ∧ p ∈ splitHeights n ∧ q ∈ splitHeights n ∧ p ≠ q := by
  simp [columnsDifferent, Finset.mem_offDiag]

theorem mem_columnsCommon (n a p q : ℕ) :
    (a,p,q) ∈ columnsCommon n ↔ a ∈ splitHeights n ∧ p ∈ splitHeights n ∧ a < p ∧ p = q := by
  simp only [columnsCommon, orderedSplits, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨b, r, ⟨⟨bm, rm⟩, br⟩, rfl, rfl, rfl⟩
    exact ⟨bm, rm, br, rfl⟩
  · rintro ⟨am, pm, ap, rfl⟩
    exact ⟨a, p, ⟨⟨am, pm⟩, ap⟩, rfl, rfl, rfl⟩

theorem mem_columnsBalanced (n a p q : ℕ) :
    (a,p,q) ∈ columnsBalanced n ↔
      0 < a ∧ a = n-a ∧ p ∈ splitHeights n ∧ q ∈ splitHeights n ∧ p < q := by
  unfold columnsBalanced
  split
  · rename_i even
    simp only [orderedSplits, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨b,c,⟨⟨bm,cm⟩,bc⟩,rfl,rfl,rfl⟩
      exact ⟨by omega, by omega, bm, cm, bc⟩
    · rintro ⟨ap, balance, pm, qm, order⟩
      exact ⟨p,q,⟨⟨pm,qm⟩,order⟩,by omega,rfl,rfl⟩
  · rename_i odd
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨ap, equal, _, _, _⟩
    exact odd ⟨by omega, by omega⟩

theorem mem_columnIndices_iff (n a p q : ℕ) :
    (a,p,q) ∈ columnIndices n ↔
      (0 < a ∧ a ≤ n-a) ∧ (0 < p ∧ p < n-p) ∧ (0 < q ∧ q < n-q) ∧
      (a = n-a → p < q) ∧ (p = q → a < p) := by
  simp only [columnIndices, Finset.mem_union, mem_columnsDifferent, mem_columnsCommon,
    mem_columnsBalanced, mem_splitHeights]
  constructor
  · rintro ((⟨⟨ap,as⟩,⟨pp,ps⟩,⟨qp,qs⟩,neq⟩ | ⟨⟨ap,as⟩,⟨pp,ps⟩,ap',rfl⟩)
      | ⟨ap,bal,⟨pp,ps⟩,⟨qp,qs⟩,order⟩)
    · exact ⟨⟨ap, as.le⟩, ⟨pp, ps⟩, ⟨qp, qs⟩, by omega, by omega⟩
    · exact ⟨⟨ap, as.le⟩, ⟨pp, ps⟩, ⟨pp, ps⟩, by omega, fun _ => ap'⟩
    · exact ⟨⟨ap, bal.le⟩, ⟨pp, ps⟩, ⟨qp, qs⟩, fun _ => order, by omega⟩
  · rintro ⟨⟨ap,as⟩,⟨pp,ps⟩,⟨qp,qs⟩,balanced,common⟩
    rcases as.lt_or_eq with small | bal
    · by_cases eq : p = q
      · exact Or.inl (Or.inr ⟨⟨ap,small⟩,⟨pp,ps⟩,common eq,eq⟩)
      · exact Or.inl (Or.inl ⟨⟨ap,small⟩,⟨pp,ps⟩,⟨qp,qs⟩,eq⟩)
    · exact Or.inr ⟨ap,bal,⟨pp,ps⟩,⟨qp,qs⟩,balanced bal⟩

def columnParam {n a p q : ℕ} (mem : (a,p,q) ∈ columnIndices n) : ColumnParameters n :=
  let h := (mem_columnIndices_iff n a p q).mp mem
  ⟨a,p,q,h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1.1,h.2.2.1.2,h.2.2.2.1,h.2.2.2.2⟩

def columnFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (columnIndices n).image fun (a,p,q) => columnShapes n a p q

theorem mem_columnFamily {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ columnFamily n ↔ ∃ p : ColumnParameters n, p.shapes = s := by
  rw [columnFamily, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,p,q⟩, mem, rfl⟩
    exact ⟨columnParam mem,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨(p.width,p.leftSplit,p.rightSplit), (mem_columnIndices_iff _ _ _ _).mpr
      ⟨⟨p.width_pos,p.width_small⟩,⟨p.left_pos,p.left_small⟩,⟨p.right_pos,p.right_small⟩,
        p.balanced_order,p.common_order⟩, rfl⟩

theorem card_columnFamily_eq (n : ℕ) :
    (columnFamily n).card = (columnIndices n).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,p,q⟩ mem ⟨b,u,v⟩ mem' eq
  have same := ColumnParameters.shapes_injective n
    (show (columnParam mem).shapes = (columnParam mem').shapes from eq)
  exact Prod.ext (congrArg ColumnParameters.width same)
    (Prod.ext (congrArg ColumnParameters.leftSplit same) (congrArg ColumnParameters.rightSplit same))

theorem columnFamily_subset (n : ℕ) : columnFamily n ⊆ tilingShapeSets n := by
  intro s mem
  obtain ⟨t,rfl⟩ := mem_columnFamily.mp mem
  rcases t with ⟨a,p,q,ap,as,pp,ps,qp,qs,balanced,common⟩
  rw [mem_tilingShapeSets_raw]
  refine ⟨ColumnParameters.card _, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  rcases le_total p q with le | le
  · exact ⟨a,p,q,ap,by omega,pp,le,by omega,rfl⟩
  · refine ⟨n-a,q,p,by omega,by omega,qp,le,by omega,?_⟩
    exact (columnShapes_swap (by omega : a ≤ n) p q).symm

theorem card_orderedSplits (n : ℕ) :
    (orderedSplits n).card = ((n-1)/2).choose 2 := by
  rw [orderedSplits, Finset.card_product_filter_lt, card_splitHeights]

theorem card_columnsCommon (n : ℕ) :
    (columnsCommon n).card = ((n-1)/2).choose 2 := by
  unfold columnsCommon
  rw [Finset.card_image_of_injective _ _, card_orderedSplits]
  rintro ⟨a,p⟩ ⟨b,q⟩ eq
  simp only [Prod.mk.injEq] at eq ⊢
  exact ⟨eq.1, eq.2.1⟩

theorem card_columnsBalanced (n : ℕ) :
    (columnsBalanced n).card = if 0 < n ∧ n%2 = 0 then ((n-1)/2).choose 2 else 0 := by
  unfold columnsBalanced
  split
  · rw [Finset.card_image_of_injective _ _, card_orderedSplits]
    intro p q eq
    exact congrArg Prod.snd eq
  · simp

theorem card_columnFamily (n : ℕ) :
    (columnFamily n).card =
      let t := (n-1)/2
      t*(t*t-t) + t.choose 2 + (if 0 < n ∧ n%2 = 0 then t.choose 2 else 0) := by
  have one : Disjoint (columnsDifferent n) (columnsCommon n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,p,q⟩ h h'
    exact ((mem_columnsDifferent _ _ _ _).mp h).2.2.2
      ((mem_columnsCommon _ _ _ _).mp h').2.2.2
  have two : Disjoint (columnsDifferent n ∪ columnsCommon n) (columnsBalanced n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,p,q⟩ h h'
    have balance := ((mem_columnsBalanced _ _ _ _).mp h').2.1
    rcases Finset.mem_union.mp h with h | h
    · have small := ((mem_splitHeights _ _).mp
        ((mem_columnsDifferent _ _ _ _).mp h).1).2
      omega
    · have small := ((mem_splitHeights _ _).mp
        ((mem_columnsCommon _ _ _ _).mp h).1).2
      omega
  rw [card_columnFamily_eq, columnIndices, Finset.card_union_of_disjoint two,
    Finset.card_union_of_disjoint one, card_columnsCommon, card_columnsBalanced,
    columnsDifferent, Finset.card_product, Finset.offDiag_card, card_splitHeights]

#print axioms ColumnParameters.shapes_injective
#print axioms columns_canonical
#print axioms card_columnFamily

end A387171

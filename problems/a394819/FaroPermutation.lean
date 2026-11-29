import FaroWords

namespace A394819

open OMA.S_oeis_a394819
open scoped List

private def weave (short long : List ℕ) (ratio start : ℕ) (shortFirst : Bool) : List ℕ :=
  (short.zipIdx start).flatMap fun (card, i) =>
    let chunk := (long.drop (i*ratio)).take ratio
    if shortFirst then card :: chunk else chunk ++ [card]

private theorem weave_perm (short long : List ℕ) (ratio start : ℕ) (shortFirst : Bool)
    (hlen : long.length = (start+short.length)*ratio) :
    (weave short long ratio start shortFirst).Perm (short ++ long.drop (start*ratio)) := by
  induction short generalizing start with
  | nil =>
    have h : long.drop (start*ratio) = [] := by
      apply List.drop_eq_nil_of_le
      simpa using hlen.le
    simp [weave, h]
  | cons card tail ih =>
    have hlen' : long.length = (start+1+tail.length)*ratio := by
      convert hlen using 2
      simp only [List.length_cons]
      omega
    have hn := ih (start+1) hlen'
    let chunk := (long.drop (start*ratio)).take ratio
    let rest := long.drop ((start+1)*ratio)
    have hsplit : chunk ++ rest = long.drop (start*ratio) := by
      simp [chunk, rest, Nat.add_mul, List.drop_take_append_drop]
    have hp : (if shortFirst then card :: chunk else chunk ++ [card]).Perm (card :: chunk) := by
      cases shortFirst
      · exact List.perm_append_comm
      · rfl
    simp only [weave, List.zipIdx_cons, List.flatMap_cons]
    change ((if shortFirst then card :: chunk else chunk ++ [card]) ++
      weave tail long ratio (start+1) shortFirst).Perm
      (card :: (tail ++ long.drop (start*ratio)))
    have ht := (hp.append hn).trans ((List.perm_append_comm_assoc chunk tail rest).cons card)
    simpa only [List.cons_append, hsplit] using ht

private theorem weave_sublists (short long : List ℕ) (ratio start : ℕ) (shortFirst : Bool)
    (hlen : long.length = (start+short.length)*ratio) :
    short <+ weave short long ratio start shortFirst ∧
      long.drop (start*ratio) <+ weave short long ratio start shortFirst := by
  induction short generalizing start with
  | nil =>
    have h : long.drop (start*ratio) = [] := by
      apply List.drop_eq_nil_of_le
      simpa using hlen.le
    simp [weave, h]
  | cons card tail ih =>
    have hlen' : long.length = (start+1+tail.length)*ratio := by
      convert hlen using 2
      simp only [List.length_cons]
      omega
    obtain ⟨hs, hl⟩ := ih (start+1) hlen'
    let chunk := (long.drop (start*ratio)).take ratio
    let rest := long.drop ((start+1)*ratio)
    let piece := if shortFirst then card :: chunk else chunk ++ [card]
    have hsplit : chunk ++ rest = long.drop (start*ratio) := by
      simp [chunk, rest, Nat.add_mul, List.drop_take_append_drop]
    have hc : [card] <+ piece := by
      cases shortFirst
      · exact List.sublist_append_right chunk [card]
      · exact List.sublist_append_left [card] chunk
    have hj : chunk <+ piece := by
      cases shortFirst
      · exact List.sublist_append_left chunk [card]
      · exact List.sublist_append_right [card] chunk
    simp only [weave, List.zipIdx_cons, List.flatMap_cons]
    change [card] ++ tail <+ piece ++ weave tail long ratio (start+1) shortFirst ∧
      long.drop (start*ratio) <+ piece ++ weave tail long ratio (start+1) shortFirst
    exact ⟨hc.append hs, hsplit ▸ hj.append hl⟩

/-- On positive divisible lengths, the Faro operation preserves exactly the cards
of the two input decks. -/
private theorem faro_preserves (left right : List ℕ) (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) :
    (faro left right).Perm (left ++ right) ∧ left <+ faro left right ∧ right <+ faro left right := by
  by_cases h : left.length ≤ right.length
  · have hd : left.length ∣ right.length := by
      rcases hdiv with hd | hd
      · exact hd
      · rw [le_antisymm h (Nat.le_of_dvd hl hd)]
    have hh : right.length = (0+left.length)*(right.length/left.length) := by
      simp [Nat.mul_div_cancel' hd]
    have hp := weave_perm left right (right.length/left.length) 0 true hh
    have hs := weave_sublists left right (right.length/left.length) 0 true hh
    simpa [faro, h, weave] using And.intro hp hs
  · have hd : right.length ∣ left.length := by
      rcases hdiv with hd | hd
      · exact (h (Nat.le_of_dvd hr hd)).elim
      · exact hd
    have hh : left.length = (0+right.length)*(left.length/right.length) := by
      simp [Nat.mul_div_cancel' hd]
    have hp := weave_perm right left (left.length/right.length) 0 false hh
    have hp' : (faro left right).Perm (right ++ left) := by
      simpa [faro, h, weave] using hp
    have hs := weave_sublists right left (left.length/right.length) 0 false hh
    refine ⟨hp'.trans List.perm_append_comm, ?_, ?_⟩
    · simpa [faro, h, weave] using hs.2
    · simpa [faro, h, weave] using hs.1

theorem faro_perm (left right : List ℕ) (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) :
    (faro left right).Perm (left ++ right) :=
  (faro_preserves left right hl hr hdiv).1

/-- Filtering the Faro output to cards occurring on only one side
recovers those cards in their original order. -/
theorem faro_filter (left right : List ℕ) (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) (keep : ℕ → Bool) :
    (right.filter keep = [] → (faro left right).filter keep = left.filter keep) ∧
      (left.filter keep = [] → (faro left right).filter keep = right.filter keep) := by
  obtain ⟨hp, hleft, hright⟩ := faro_preserves left right hl hr hdiv
  have hf := (hp.filter keep).length_eq
  rw [List.filter_append, List.length_append] at hf
  constructor
  · intro h
    exact ((hleft.filter keep).eq_of_length (by simp [h] at hf; exact hf.symm)).symm
  · intro h
    exact ((hright.filter keep).eq_of_length (by simp [h] at hf; exact hf.symm)).symm

def blockCards {n : ℕ} (width : ℕ) (i : Fin n) : List ℕ :=
  List.range' (i.val*width) width

theorem length_blockCards_flatMap {n : ℕ} (width : ℕ) (labels : List (Fin n)) :
    (labels.flatMap (blockCards width)).length = labels.length * width := by
  induction labels with
  | nil => simp
  | cons i tail ih => simp [blockCards, Nat.add_mul, ih, Nat.add_comm]

/-- Any generated output is a permutation of the concatenated leaf blocks.
This holds before imposing that each block is used once. -/
theorem generated_leaf_blocks {n width : ℕ} (hw : 0 < width) {p : List ℕ}
    (hp : Generated n width p) :
    ∃ labels : List (Fin n), labels ≠ [] ∧ p.Perm (labels.flatMap (blockCards width)) := by
  induction hp with
  | block i =>
    exact ⟨[i], by simp, by simp [blockCards]⟩
  | concat hl hr ihl ihr =>
    obtain ⟨l, hlne, hpl⟩ := ihl
    obtain ⟨r, _, hpr⟩ := ihr
    refine ⟨l++r, by simp [hlne], ?_⟩
    rw [List.flatMap_append]
    exact hpl.append hpr
  | @shuffle left right hl hr hdiv ihl ihr =>
    obtain ⟨l, hlne, hpl⟩ := ihl
    obtain ⟨r, hrne, hpr⟩ := ihr
    have hlpos : 0 < left.length := by
      rw [hpl.length_eq, length_blockCards_flatMap]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hlne) hw
    have hrpos : 0 < right.length := by
      rw [hpr.length_eq, length_blockCards_flatMap]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hrne) hw
    refine ⟨l++r, by simp [hlne], ?_⟩
    rw [List.flatMap_append]
    exact (faro_perm left right hlpos hrpos hdiv).trans (hpl.append hpr)

/-- A generated deck that is a permutation of all cards uses each block
exactly once, and its leaf order is a listing of the block labels. -/
theorem generated_complete_leaf_order {n width : ℕ} (hw : 0 < width) {p : List ℕ}
    (hp : Generated n width p) (hperm : p.Perm (List.range (n*width))) :
    ∃ labels : List (Fin n), labels.Nodup ∧ (∀ i, i ∈ labels) ∧
      p.Perm (labels.flatMap (blockCards width)) := by
  obtain ⟨labels, _, hl⟩ := generated_leaf_blocks hw hp
  have hfull := hperm.symm.trans hl
  have hnodup : labels.Nodup := by
    have hpair := (List.nodup_flatMap.mp (hfull.nodup (List.nodup_range))).2
    apply hpair.imp
    intro a b hdisjoint he
    subst b
    have hm : a.val*width ∈ blockCards width a := by
      simp [blockCards, List.mem_range'_1, hw]
    exact (List.disjoint_left.mp hdisjoint) hm hm
  have hlen : labels.length = n := by
    have he := hfull.length_eq
    rw [List.length_range, length_blockCards_flatMap] at he
    exact (Nat.eq_of_mul_eq_mul_right hw he).symm
  have hs : labels.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup, hlen, Fintype.card_fin]
  refine ⟨labels, hnodup, fun i => ?_, hl⟩
  exact List.mem_toFinset.mp (hs.symm ▸ Finset.mem_univ i)

/-- The label word of one ordered block is a constant word. -/
theorem blockCards_labels {n width : ℕ} (hw : 0 < width) (i : Fin n) :
    (blockCards width i).map (fun card => card / width) = List.replicate width i.val := by
  apply List.ext_getElem
  · simp [blockCards]
  · intro j hj _
    have hj' : j < width := by simpa [blockCards] using hj
    simp only [blockCards, List.getElem_map, List.getElem_range', List.getElem_replicate,
      Nat.one_mul]
    rw [Nat.mul_comm i.val width, Nat.mul_add_div hw, Nat.div_eq_of_lt hj', Nat.add_zero]

/-- A list is recovered from its labels and the ordered list in each label fiber. -/
theorem list_eq_of_labels_and_fibers {α : Type*} (label : α → ℕ) (left right : List α)
    (hlabels : left.map label = right.map label)
    (hfibers : ∀ i, left.filter (fun a => label a == i) =
      right.filter (fun a => label a == i)) :
    left = right := by
  induction left generalizing right with
  | nil => simpa using hlabels.symm
  | cons a left ih =>
    cases right with
    | nil => simp at hlabels
    | cons b right =>
      have hl := List.cons.inj hlabels
      have hhead : a = b := by
        have h := hfibers (label a)
        simpa [hl.1] using congrArg List.head? h
      subst b
      congr 1
      apply ih right hl.2
      intro i
      have h := hfibers i
      by_cases hi : label a = i
      · simpa [hi] using h
      · simpa [hi] using h

private def blockFiber (width label : ℕ) (deck : List ℕ) : List ℕ :=
  deck.filter (fun card => card / width == label)

private def OrderedFibers (n width : ℕ) (deck : List ℕ) : Prop :=
  ∀ label, blockFiber width label deck = [] ∨
    ∃ i : Fin n, i.val = label ∧ blockFiber width label deck = blockCards width i

private theorem combine_fibers {n width : ℕ} (hw : 0 < width) {left right output : List ℕ}
    (hl : OrderedFibers n width left) (hr : OrderedFibers n width right)
    (hnd : (left ++ right).Nodup)
    (hcombine : ∀ label, blockFiber width label left = [] ∨ blockFiber width label right = [] →
      blockFiber width label output = blockFiber width label left ++ blockFiber width label right) :
    OrderedFibers n width output := by
  intro label
  have hempty : blockFiber width label left = [] ∨ blockFiber width label right = [] := by
    rcases hl label with hl0 | ⟨i, hi, hli⟩
    · exact Or.inl hl0
    rcases hr label with hr0 | ⟨j, hj, hrj⟩
    · exact Or.inr hr0
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    subst j
    have hm : i.val*width ∈ blockCards width i := by
      simp [blockCards, List.mem_range'_1, hw]
    have hml : i.val*width ∈ left := List.mem_of_mem_filter (hli.symm ▸ hm)
    have hmr : i.val*width ∈ right := List.mem_of_mem_filter (hrj.symm ▸ hm)
    exact ((List.nodup_append'.mp hnd).2.2 hml hmr).elim
  rw [hcombine label hempty]
  rcases hempty with h | h
  · simpa [h] using hr label
  · simpa [h] using hl label

private theorem generated_ordered_fibers {n width : ℕ} (hw : 0 < width) {p : List ℕ}
    (hp : Generated n width p) (hnd : p.Nodup) : OrderedFibers n width p := by
  induction hp with
  | block i =>
    intro label
    have he (card : ℕ) (hcard : card ∈ blockCards width i) : card / width = i.val := by
      have hmem : card / width ∈ (blockCards width i).map (fun c => c / width) :=
        List.mem_map_of_mem hcard
      rw [blockCards_labels hw i] at hmem
      exact (List.mem_replicate.mp hmem).2
    by_cases hi : i.val = label
    · right
      refine ⟨i, hi, List.filter_eq_self.mpr ?_⟩
      intro c hc
      simp [he c hc, hi]
    · left
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      simp [he c hc, hi]
  | @concat left right hp₁ hp₂ ih₁ ih₂ =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append'.mp hnd
    exact combine_fibers hw (ih₁ hl) (ih₂ hr) hnd
      (fun _ _ => by simp [blockFiber])
  | @shuffle left right hp₁ hp₂ hdiv ih₁ ih₂ =>
    have hpos {l : List ℕ} (h : Generated n width l) : 0 < l.length := by
      obtain ⟨labels, hl, hp⟩ := generated_leaf_blocks hw h
      rw [hp.length_eq, length_blockCards_flatMap]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hl) hw
    have hnd' := (faro_perm left right (hpos hp₁) (hpos hp₂) hdiv).nodup hnd
    obtain ⟨hl, hr, _⟩ := List.nodup_append'.mp hnd'
    apply combine_fibers hw (ih₁ hl) (ih₂ hr) hnd'
    intro label he
    obtain ⟨hf₁, hf₂⟩ := faro_filter left right (hpos hp₁) (hpos hp₂) hdiv
      (fun card => card / width == label)
    rcases he with h | h
    · rw [h, List.nil_append]
      exact hf₂ h
    · rw [h, List.append_nil]
      exact hf₁ h

/-- The projection to block labels is injective on generated full permutations. -/
theorem full_deck_eq_of_label_word {n width : ℕ} (hw : 0 < width) {left right : List ℕ}
    (hl : Generated n width left) (hr : Generated n width right)
    (hpl : left.Perm (List.range (n*width))) (hpr : right.Perm (List.range (n*width)))
    (hword : left.map (fun x => x/width) = right.map (fun x => x/width)) : left = right := by
  apply list_eq_of_labels_and_fibers (fun x => x/width) left right hword
  intro label
  change blockFiber width label left = blockFiber width label right
  have hperm := (hpl.trans hpr.symm).filter (fun x => x/width == label)
  change (blockFiber width label left).Perm (blockFiber width label right) at hperm
  rcases generated_ordered_fibers hw hl (hpl.symm.nodup List.nodup_range) label with hl0 | ⟨i, hi, hli⟩
  · exact hl0.trans (List.perm_nil.mp (hl0 ▸ hperm.symm)).symm
  rcases generated_ordered_fibers hw hr (hpr.symm.nodup List.nodup_range) label with hr0 | ⟨j, hj, hrj⟩
  · exact (List.perm_nil.mp (hr0 ▸ hperm)).trans hr0.symm
  have he : i = j := Fin.ext (hi.trans hj.symm)
  exact hli.trans (he ▸ hrj.symm)

end A394819

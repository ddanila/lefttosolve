import FaroOrbit

namespace A394819

open OMA.S_oeis_a394819

theorem label_word_length_pos {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) : 0 < word.length := by
  obtain ⟨p, hp, hpw⟩ := lift_generated_labels hw h
  obtain ⟨labels, hne, hperm⟩ := generated_leaf_blocks hw hp
  rw [← hpw, List.length_map, hperm.length_eq, length_blockCards_flatMap]
  exact Nat.mul_pos (List.length_pos_of_ne_nil hne) hw

/-- A relabeling may change the ambient block count when its new labels
stay within the new bound. -/
theorem map_generated_of_bound {n m width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) (f : ℕ → ℕ)
    (hf : ∀ a ∈ word, f a < m) :
    LabelGenerated m width (word.map f) := by
  induction h with
  | block i =>
    have hi : i.val ∈ List.replicate width i.val := List.mem_replicate.mpr ⟨hw.ne', rfl⟩
    rw [List.map_replicate]
    exact LabelGenerated.block ⟨f i.val, hf _ hi⟩
  | concat _ _ hl hr =>
    rw [List.map_append]
    exact LabelGenerated.concat
      (hl (fun a ha => hf a (List.mem_append_left _ ha)))
      (hr (fun a ha => hf a (List.mem_append_right _ ha)))
  | shuffle h₁ h₂ hd hl hr =>
    have hp := faro_perm _ _ (label_word_length_pos hw h₁) (label_word_length_pos hw h₂) hd
    rw [map_faro]
    exact LabelGenerated.shuffle
      (hl (fun a ha => hf a (hp.mem_iff.mpr (List.mem_append_left _ ha))))
      (hr (fun a ha => hf a (hp.mem_iff.mpr (List.mem_append_right _ ha))))
      (by simpa only [List.length_map] using hd)

/-- Canonical normalization places an arbitrary generated subword in
the block set indexed by its distinct labels. -/
theorem canonical_generated_subword {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) :
    LabelGenerated word.eraseDups.length width (canonical word) := by
  apply map_generated_of_bound hw h
  intro a ha
  exact List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr ha)

/-- A subword using each active label once per card is full on its smaller
canonical label set. -/
theorem canonical_full_subword {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (hg : LabelGenerated n width word) (hh : ∀ a ∈ word, word.count a = width) :
    canonical word ∈ canonicalFullWords word.eraseDups.length width := by
  refine ⟨⟨canonical_generated_subword hw hg, ?_⟩, canonical_idempotent word⟩
  intro i
  let a := word.eraseDups[i.val]
  have hm : a ∈ word.eraseDups := List.getElem_mem _
  have ha : a ∈ word := List.mem_eraseDups.mp hm
  have hi : word.eraseDups.idxOf a = i.val := (eraseDups_nodup word).idxOf_getElem i.val i.isLt
  rw [← hi, canonical_count word ha]
  exact hh a ha

theorem fullLabelWords_length {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : word ∈ fullLabelWords n width) : word.length = n * width := by
  obtain ⟨deck, hg, hword⟩ := lift_generated_labels hw h.1
  have hp := (full_perm_iff_label_count hw hg).mpr (by rw [hword]; exact h.2)
  rw [← hword, List.length_map, hp.length_eq, List.length_range]

theorem subword_length {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (hg : LabelGenerated n width word) (hh : ∀ a ∈ word, word.count a = width) :
    word.length = word.eraseDups.length * width := by
  have h := fullLabelWords_length hw (canonical_full_subword hw hg hh).1
  simpa only [canonical, List.length_map] using h

/-- An active label in a generated word has multiplicity divisible by the
block width, even before imposing that all blocks occur once. -/
theorem label_count_dvd {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) {a : ℕ} (ha : a ∈ word) :
    width ∣ word.count a := by
  let i : Fin n := ⟨a, generated_label_lt hw h ha⟩
  obtain ⟨deck, hg, hp⟩ := lift_generated_labels hw h
  obtain ⟨labels, _, hl⟩ := generated_leaf_blocks hw hg
  have hc := (hl.map (fun card => card/width)).count_eq a
  rw [hp] at hc
  have he := label_count_blocks hw labels i
  exact hc.trans he ▸ dvd_mul_left _ _

private theorem children_once_of_perm {n width : ℕ} (hw : 0 < width)
    {left right parent : List ℕ} (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hp : parent.Perm (left ++ right)) (hf : ∀ a ∈ parent, parent.count a = width) :
    (∀ a ∈ left, left.count a = width) ∧ (∀ a ∈ right, right.count a = width) ∧
      left.Disjoint right := by
  have htotal (a : ℕ) (ha : a ∈ left ++ right) : left.count a + right.count a = width := by
    rw [← List.count_append, ← hp.count_eq]
    exact hf a (hp.mem_iff.mpr ha)
  have hleft (a : ℕ) (ha : a ∈ left) : left.count a = width := by
    have ht := htotal a (List.mem_append_left _ ha)
    have h := Nat.le_of_dvd (List.count_pos_iff.mpr ha) (label_count_dvd hw hl ha)
    omega
  have hright (a : ℕ) (ha : a ∈ right) : right.count a = width := by
    have ht := htotal a (List.mem_append_right _ ha)
    have h := Nat.le_of_dvd (List.count_pos_iff.mpr ha) (label_count_dvd hw hr ha)
    omega
  refine ⟨hleft, hright, List.disjoint_left.mpr (fun a ha hb => ?_)⟩
  have ht := htotal a (List.mem_append_left _ ha)
  rw [hleft a ha, hright a hb] at ht
  omega

theorem concat_children_once {n width : ℕ} (hw : 0 < width)
    {left right : List ℕ} (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hf : ∀ a ∈ left ++ right, (left ++ right).count a = width) :
    (∀ a ∈ left, left.count a = width) ∧ (∀ a ∈ right, right.count a = width) ∧
      left.Disjoint right :=
  children_once_of_perm hw hl hr (List.Perm.refl _) hf

/-- The two children of a full expression use disjoint label sets and are
themselves full on their own labels. -/
theorem faro_children_once {n width : ℕ} (hw : 0 < width)
    {left right : List ℕ} (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hd : left.length ∣ right.length ∨ right.length ∣ left.length)
    (hf : ∀ a ∈ faro left right, (faro left right).count a = width) :
    (∀ a ∈ left, left.count a = width) ∧ (∀ a ∈ right, right.count a = width) ∧
      left.Disjoint right :=
  children_once_of_perm hw hl hr (faro_perm _ _ (label_word_length_pos hw hl)
    (label_word_length_pos hw hr) hd) hf

end A394819

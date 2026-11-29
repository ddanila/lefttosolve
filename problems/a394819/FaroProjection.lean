import FaroPermutation

namespace A394819

open OMA.S_oeis_a394819

/-- Generating rules on block labels. Each leaf is a constant word. -/
inductive LabelGenerated (n width : ℕ) : List ℕ → Prop
  | block (i : Fin n) : LabelGenerated n width (List.replicate width i.val)
  | concat {left right : List ℕ} : LabelGenerated n width left →
      LabelGenerated n width right → LabelGenerated n width (left ++ right)
  | shuffle {left right : List ℕ} : LabelGenerated n width left →
      LabelGenerated n width right →
      (left.length ∣ right.length ∨ right.length ∣ left.length) →
      LabelGenerated n width (faro left right)

/-- Projecting a generated deck to labels preserves its generating derivation. -/
theorem generated_labels {n width : ℕ} (hw : 0 < width) {deck : List ℕ}
    (h : Generated n width deck) :
    LabelGenerated n width (deck.map (fun card => card / width)) := by
  induction h with
  | block i =>
    change LabelGenerated n width ((blockCards width i).map _)
    rw [blockCards_labels hw i]
    exact .block i
  | concat _ _ hl hr =>
    simpa only [List.map_append] using LabelGenerated.concat hl hr
  | shuffle _ _ hdiv hl hr =>
    rw [map_faro]
    exact .shuffle hl hr (by simpa only [List.length_map] using hdiv)

/-- Every generated label word lifts to an actual card-level derivation. -/
theorem lift_generated_labels {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) :
    ∃ deck, Generated n width deck ∧ deck.map (fun card => card / width) = word := by
  induction h with
  | block i => exact ⟨blockCards width i, .block i, blockCards_labels hw i⟩
  | concat _ _ ihl ihr =>
    obtain ⟨left, hl, hleft⟩ := ihl
    obtain ⟨right, hr, hright⟩ := ihr
    exact ⟨left ++ right, .concat hl hr, by rw [List.map_append, hleft, hright]⟩
  | shuffle _ _ hdiv ihl ihr =>
    obtain ⟨left, hl, hleft⟩ := ihl
    obtain ⟨right, hr, hright⟩ := ihr
    have hd := hdiv
    rw [← hleft, ← hright, List.length_map, List.length_map] at hd
    exact ⟨faro left right, .shuffle hl hr hd, by rw [map_faro, hleft, hright]⟩

private theorem all_block_cards (n width : ℕ) :
    (List.finRange n).flatMap (blockCards width) = List.range (n*width) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    change (List.finRange n).flatMap (blockCards width) ++
      (List.range' (n*width) width ++ []) = _
    rw [ih, List.append_nil, List.range_eq_range', List.range_eq_range']
    simpa [Nat.succ_mul] using (List.range'_append_1 (s := 0) (m := n*width) (n := width))

private theorem label_count_blocks {n width : ℕ} (hw : 0 < width) (labels : List (Fin n))
    (i : Fin n) :
    ((labels.flatMap (blockCards width)).map (fun card => card / width)).count i.val =
      labels.count i * width := by
  induction labels with
  | nil => simp
  | cons head tail ih =>
    simp only [List.flatMap_cons, List.map_append, blockCards_labels hw, List.count_append,
      ih, List.count_replicate, List.count_cons, beq_iff_eq]
    by_cases h : head = i
    · subst head
      simp [Nat.add_mul, Nat.add_comm]
    · have hn : head.val ≠ i.val := fun he => h (Fin.ext he)
      simp [h, hn]

/-- For generated decks, the full permutation condition is equivalent to
each block label occurring exactly as often as its width. -/
theorem full_perm_iff_label_count {n width : ℕ} (hw : 0 < width) {deck : List ℕ}
    (hg : Generated n width deck) :
    deck.Perm (List.range (n*width)) ↔
      ∀ i : Fin n, (deck.map (fun card => card / width)).count i.val = width := by
  obtain ⟨labels, _, hp⟩ := generated_leaf_blocks hw hg
  have hcount (i : Fin n) :
      (deck.map (fun card => card / width)).count i.val = labels.count i * width :=
    ((hp.map (fun card => card / width)).count_eq _).trans (label_count_blocks hw labels i)
  constructor
  · intro h i
    rw [((h.map (fun card => card / width)).count_eq _), ← all_block_cards, label_count_blocks hw]
    simp
  · intro h
    have he : labels.Perm (List.finRange n) := by
      apply List.perm_iff_count.mpr
      intro i
      have hh := (hcount i).symm.trans (h i)
      have hi : labels.count i = 1 := Nat.eq_of_mul_eq_mul_right hw (by simpa using hh)
      simpa using hi
    rw [← all_block_cards]
    exact hp.trans (he.flatMap (fun _ _ => List.Perm.refl _))

/-- The statement counts exactly the generated label words with the
prescribed multiplicities. -/
theorem permutationCount_eq_label_encard {n width : ℕ} (hw : 0 < width) :
    permutationCount n width =
      {word : List ℕ | LabelGenerated n width word ∧
        ∀ i : Fin n, word.count i.val = width}.encard := by
  let decks := {deck : List ℕ | Generated n width deck ∧ deck.Perm (List.range (n*width))}
  let words := {word : List ℕ | LabelGenerated n width word ∧
    ∀ i : Fin n, word.count i.val = width}
  let project : decks → words := fun d => ⟨d.val.map (fun card => card/width),
    generated_labels hw d.property.1,
    (full_perm_iff_label_count hw d.property.1).mp d.property.2⟩
  have hi : Function.Injective project := by
    intro x y h
    apply Subtype.ext
    exact full_deck_eq_of_label_word hw x.property.1 y.property.1 x.property.2 y.property.2
      (congrArg Subtype.val h)
  have hs : Function.Surjective project := by
    intro word
    obtain ⟨deck, hg, hproj⟩ := lift_generated_labels hw word.property.1
    have hp := (full_perm_iff_label_count hw hg).mpr (by rw [hproj]; exact word.property.2)
    exact ⟨⟨deck,hg,hp⟩, Subtype.ext hproj⟩
  exact Set.encard_congr (Equiv.ofBijective project ⟨hi, hs⟩)

end A394819

import FaroJoin

namespace A394819

open OMA.S_oeis_a394819

private theorem split_sizes {n width : ℕ} (hw : 0 < width)
    {left right word : List ℕ} (hl : LabelGenerated n width left)
    (hr : LabelGenerated n width right)
    (hc : ∀ a ∈ left, left.count a = width)
    (hd : ∀ a ∈ right, right.count a = width)
    (hp : word.Perm (left ++ right)) (hlen : word.length = n * width) :
    0 < left.eraseDups.length ∧ 0 < right.eraseDups.length ∧
      left.eraseDups.length + right.eraseDups.length = n := by
  have hleft := subword_length hw hl hc
  have hright := subword_length hw hr hd
  have hposl := label_word_length_pos hw hl
  have hposr := label_word_length_pos hw hr
  rw [hleft] at hposl
  rw [hright] at hposr
  refine ⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hposl),
    Nat.pos_of_ne_zero (by intro h; simp [h] at hposr), ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hw
  rw [Nat.add_mul, ← hleft, ← hright, ← List.length_append, ← hp.length_eq, hlen]

/-- A full canonical word is either the single-block word or is produced
by the join rule from two full canonical words on fewer blocks. -/
theorem canonicalFullWords_decompose {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : word ∈ canonicalFullWords n width) :
    (n = 1 ∧ word = List.replicate width 0) ∨
      ∃ i j, 0 < i ∧ 0 < j ∧ i + j = n ∧
        ∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords j width,
          word ∈ joinPatterns i j left right := by
  obtain ⟨⟨hg, hcount⟩, hcanon⟩ := h
  have hlen := fullLabelWords_length hw (show word ∈ fullLabelWords n width from ⟨hg, hcount⟩)
  have hf (a : ℕ) (ha : a ∈ word) : word.count a = width :=
    hcount ⟨a, generated_label_lt hw hg ha⟩
  cases hg with
  | block k =>
    have hn : n = 1 := by
      simp only [List.length_replicate] at hlen
      exact (Nat.eq_of_mul_eq_mul_right hw (by simpa only [Nat.one_mul] using hlen)).symm
    have hz : k.val = 0 := by have := k.isLt; omega
    exact Or.inl ⟨hn, by simp [hz]⟩
  | concat hl hr =>
    obtain ⟨hc, hd, hdisj⟩ := concat_children_once hw hl hr hf
    obtain ⟨hi, hj, hij⟩ := split_sizes hw hl hr hc hd (List.Perm.refl _) hlen
    refine Or.inr ⟨_, _, hi, hj, hij, _, canonical_full_subword hw hl hc,
      _, canonical_full_subword hw hr hd, ?_⟩
    rw [← hcanon, canonical_append_disjoint _ _ hdisj]
    unfold joinPatterns
    split <;> simp
  | shuffle hl hr hdiv =>
    obtain ⟨hc, hd, hdisj⟩ := faro_children_once hw hl hr hdiv hf
    have hposl := label_word_length_pos hw hl
    have hposr := label_word_length_pos hw hr
    have hp := faro_perm _ _ hposl hposr hdiv
    obtain ⟨hi, hj, hij⟩ := split_sizes hw hl hr hc hd hp hlen
    have hblocks := hdiv
    rw [subword_length hw hl hc, subword_length hw hr hd,
      Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw] at hblocks
    refine Or.inr ⟨_, _, hi, hj, hij, _, canonical_full_subword hw hl hc,
      _, canonical_full_subword hw hr hd, ?_⟩
    rw [← hcanon, canonical_faro_join _ _ hdisj hposl hposr hdiv]
    simp [joinPatterns, hblocks]

end A394819

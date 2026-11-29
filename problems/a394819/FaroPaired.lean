import FaroBalance

namespace A394819

abbrev WordPair := List ℕ × List ℕ

def joinPatternPairs (i j : ℕ) (left right : WordPair) : List WordPair :=
  (joinPatterns i j left.1 right.1).zip (joinPatterns i j left.2 right.2)

private theorem joinPatterns_length_eq (i j : ℕ) (left right left' right' : List ℕ) :
    (joinPatterns i j left right).length = (joinPatterns i j left' right').length := by
  by_cases h : i ∣ j ∨ j ∣ i <;> simp [joinPatterns, h]

theorem map_fst_joinPatternPairs (i j : ℕ) (left right : WordPair) :
    (joinPatternPairs i j left right).map Prod.fst = joinPatterns i j left.1 right.1 :=
  List.map_fst_zip (joinPatterns_length_eq ..).le

theorem map_snd_joinPatternPairs (i j : ℕ) (left right : WordPair) :
    (joinPatternPairs i j left right).map Prod.snd = joinPatterns i j left.2 right.2 :=
  List.map_snd_zip (joinPatterns_length_eq ..).ge

/-- Simultaneous canonical evaluation of an expression at two widths. -/
inductive PairedPatterns (width width' : ℕ) : ℕ → WordPair → Prop
  | block : PairedPatterns width width' 1 (List.replicate width 0, List.replicate width' 0)
  | join {i j : ℕ} {left right result : WordPair} :
      PairedPatterns width width' i left →
      PairedPatterns width width' j right →
      result ∈ joinPatternPairs i j left right →
      PairedPatterns width width' (i+j) result

theorem PairedPatterns.swap {width width' n : ℕ} {words : WordPair}
    (h : PairedPatterns width width' n words) : PairedPatterns width' width n words.swap := by
  induction h with
  | block => exact .block
  | @join i j left right result _ _ hm hl hr =>
    apply PairedPatterns.join hl hr
    have hs : (joinPatternPairs i j left right).map Prod.swap =
        joinPatternPairs i j left.swap right.swap := List.zip_swap ..
    rw [← hs]
    exact List.mem_map_of_mem hm

theorem PairedPatterns.full {width width' n : ℕ} {words : WordPair}
    (h : PairedPatterns width width' n words) (hw : 0 < width) (hw' : 0 < width') :
    words.1 ∈ canonicalFullWords n width ∧ words.2 ∈ canonicalFullWords n width' := by
  induction h with
  | block => exact ⟨singleBlock_canonicalFullWords _, singleBlock_canonicalFullWords _⟩
  | @join i j left right result _ _ hm hl hr =>
    have hm₁ := List.mem_map_of_mem (f := Prod.fst) hm
    have hm₂ := List.mem_map_of_mem (f := Prod.snd) hm
    rw [map_fst_joinPatternPairs] at hm₁
    rw [map_snd_joinPatternPairs] at hm₂
    exact ⟨joinPatterns_canonicalFullWords hw hl.1 hr.1 hm₁,
      joinPatterns_canonicalFullWords hw' hl.2 hr.2 hm₂⟩

theorem pairedPatterns_left {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (word : List ℕ) :
    (∃ other, PairedPatterns width width' n (word, other)) ↔
      word ∈ canonicalFullWords n width := by
  constructor
  · rintro ⟨other, h⟩
    exact (h.full hw hw').1
  · induction n using Nat.strong_induction_on generalizing word with
    | h n ih =>
      intro h
      rcases canonicalFullWords_decompose hw h with
        ⟨rfl, rfl⟩ | ⟨i, j, hi, hj, rfl, left, hl, right, hr, hm⟩
      · exact ⟨_, .block⟩
      · obtain ⟨left', hleft⟩ := ih i (by omega) left hl
        obtain ⟨right', hright⟩ := ih j (by omega) right hr
        rw [← map_fst_joinPatternPairs i j (left, left') (right, right')] at hm
        obtain ⟨⟨result, other⟩, hmem, rfl⟩ := List.mem_map.mp hm
        exact ⟨other, .join hleft hright hmem⟩

theorem pairedPatterns_right {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (word : List ℕ) :
    (∃ other, PairedPatterns width width' n (other, word)) ↔
      word ∈ canonicalFullWords n width' := by
  rw [← pairedPatterns_left (width' := width) hw' hw]
  exact exists_congr fun other => ⟨fun h => h.swap, fun h => h.swap⟩

theorem patternTable_exists_paired {width width' n : ℕ} (hw : 0 < width)
    (hw' : 0 < width') (hn : 0 < n) (word : List ℕ) :
    word ∈ (patternTable width n)[n]! ↔
      ∃ other ∈ (patternTable width' n)[n]!, PairedPatterns width width' n (word, other) := by
  rw [mem_patternTable hw n hn, ← pairedPatterns_left hw hw']
  constructor
  · rintro ⟨other, h⟩
    exact ⟨other, (mem_patternTable hw' n hn other).mpr (h.full hw hw').2, h⟩
  · rintro ⟨other, _, h⟩
    exact ⟨other, h⟩

end A394819

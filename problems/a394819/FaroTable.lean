import FaroConstruct

namespace A394819

theorem patternTable_size (width n : ℕ) : (patternTable width n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (patternTable width (n+2)).size = n+2+1
      rw [patternTable, Array.size_push, ih]

/-- Extending the table does not change an already computed block count. -/
theorem patternTable_prefix (width n j : ℕ) (hj : j ≤ n) :
    (patternTable width (n+1))[j]! = (patternTable width n)[j]! := by
  cases n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n =>
    have hl : j < (patternTable width (n+1)).size := by rw [patternTable_size]; omega
    change (patternTable width (n+2))[j]! = (patternTable width (n+1))[j]!
    simp only [getElem!_def]
    rw [patternTable.eq_3, Array.getElem?_push_lt hl]
    rw [getElem?_pos (patternTable width (n+1)) j hl]

private theorem patternTable_entry (width n j : ℕ) (hj : j ≤ n) :
    (patternTable width n)[j]! = (patternTable width j)[j]! := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rfl
    · have hle : j ≤ n := by omega
      rw [patternTable_prefix width n j hle, ih hle]

private theorem patternTable_last (width n : ℕ) :
    (patternTable width (n+2))[n+2]! =
      distinctPatterns ((List.range (n+1)).flatMap fun k =>
        (patternTable width (n+1))[k+1]!.flatMap fun left =>
          (patternTable width (n+1))[n+2-(k+1)]!.flatMap fun right =>
            joinPatterns (k+1) (n+2-(k+1)) left right) := by
  rw [patternTable.eq_3]
  simp only [getElem!_def, Array.getElem?_push, patternTable_size,
    if_true]

theorem mem_patternTable {width : ℕ} (hw : 0 < width) (n : ℕ) (hn : 0 < n)
    (word : List ℕ) :
    word ∈ (patternTable width n)[n]! ↔ word ∈ canonicalFullWords n width := by
  induction n using Nat.strong_induction_on generalizing word with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        change word ∈ [List.replicate width 0] ↔ _
        constructor
        · intro h
          rw [List.mem_singleton.mp h]
          exact singleBlock_canonicalFullWords width
        · intro h
          rcases canonicalFullWords_decompose hw h with ⟨_, he⟩ | ⟨i, j, hi, hj, he, _⟩
          · exact List.mem_singleton.mpr he
          · omega
      | succ n =>
        change word ∈ (patternTable width (n+2))[n+2]! ↔ _
        rw [patternTable_last, mem_distinctPatterns]
        simp only [List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨k, hk, left, hl, right, hr, hm⟩
          have hi : 0 < k+1 := by omega
          have hj : 0 < n+2-(k+1) := by omega
          rw [patternTable_entry width (n+1) (k+1) (by omega)] at hl
          rw [patternTable_entry width (n+1) (n+2-(k+1)) (by omega)] at hr
          have h := joinPatterns_canonicalFullWords hw
            ((ih (k+1) (by omega) hi left).mp hl)
            ((ih (n+2-(k+1)) (by omega) hj right).mp hr) hm
          rwa [show k+1+(n+2-(k+1)) = n+2 by omega] at h
        · intro h
          rcases canonicalFullWords_decompose hw h with ⟨he, _⟩ | ⟨i, j, hi, hj, he, left, hl, right, hr, hm⟩
          · omega
          · have hi' : i-1+1 = i := by omega
            have hj' : n+2-i = j := by omega
            refine ⟨i-1, by omega, left, ?_, right, ?_, ?_⟩
            · rw [hi', patternTable_entry width (n+1) i (by omega)]
              exact (ih i (by omega) hi left).mpr hl
            · rw [hi', hj', patternTable_entry width (n+1) j (by omega)]
              exact (ih j (by omega) hj right).mpr hr
            · rwa [hi', hj']

theorem patternTable_last_nodup (width n : ℕ) :
    ((patternTable width n)[n]!).Nodup := by
  cases n with
  | zero => simp [patternTable]
  | succ n =>
    cases n with
    | zero => simp [patternTable]
    | succ n =>
      rw [patternTable_last]
      exact distinctPatterns_nodup _

theorem canonicalFullWords_encard_eq_patternCount {n width : ℕ}
    (hw : 0 < width) (hn : 0 < n) :
    (canonicalFullWords n width).encard = (patternCount n width : ℕ∞) := by
  let words := (patternTable width n)[n]!
  have he : (↑words.toFinset : Set (List ℕ)) = canonicalFullWords n width := by
    ext word
    rw [Finset.mem_coe, List.mem_toFinset]
    exact mem_patternTable hw n hn word
  rw [← he, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup (patternTable_last_nodup width n)]
  rfl

theorem permutationCount_eq_patternCount {n width : ℕ} (hw : 0 < width) (hn : 0 < n) :
    OMA.S_oeis_a394819.permutationCount n width =
      (patternCount n width : ℕ∞) * (n.factorial : ℕ∞) := by
  rw [permutationCount_eq_factorial_mul hw, canonicalFullWords_encard_eq_patternCount hw hn]

end A394819

import FaroPaired

namespace A394819

private def encodePair (pair : WordPair) : List ℕ :=
  pair.1.length :: pair.1 ++ pair.2

private def decodePair : List ℕ → WordPair
  | [] => ([], [])
  | length :: payload => (payload.take length, payload.drop length)

private theorem decode_encodePair (pair : WordPair) : decodePair (encodePair pair) = pair := by
  cases pair
  simp [decodePair, encodePair]

private def distinctPairs (pairs : List WordPair) : List WordPair :=
  (distinctPatterns (pairs.map encodePair)).map decodePair

private theorem mem_distinctPairs (word : WordPair) (pairs : List WordPair) :
    word ∈ distinctPairs pairs ↔ word ∈ pairs := by
  simp only [distinctPairs, List.mem_map, mem_distinctPatterns]
  constructor
  · rintro ⟨_, ⟨pair, hp, rfl⟩, hdec⟩
    rw [decode_encodePair] at hdec
    exact hdec ▸ hp
  · intro h
    exact ⟨encodePair word, ⟨word, h, rfl⟩, decode_encodePair word⟩

private theorem distinctPairs_nodup (pairs : List WordPair) : (distinctPairs pairs).Nodup := by
  apply (distinctPatterns_nodup _).map_on
  intro left hl right hr he
  obtain ⟨left, _, rfl⟩ := List.mem_map.mp ((mem_distinctPatterns _ _).mp hl)
  obtain ⟨right, _, rfl⟩ := List.mem_map.mp ((mem_distinctPatterns _ _).mp hr)
  simpa only [decode_encodePair] using congrArg encodePair he

def pairedCandidates (previous : Array (List WordPair)) (n : ℕ) : List WordPair :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    previous[i]!.flatMap fun left =>
      previous[j]!.flatMap fun right => joinPatternPairs i j left right

def pairedTable (w w' : ℕ) : ℕ → Array (List WordPair)
  | 0 => #[[]]
  | 1 => #[[], [(List.replicate w 0, List.replicate w' 0)]]
  | n+2 =>
    let previous := pairedTable w w' (n+1)
    previous.push (distinctPairs (pairedCandidates previous n))

private theorem pairedTable_size (w w' n : ℕ) : (pairedTable w w' n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (pairedTable w w' (n+2)).size = n+2+1
      rw [pairedTable, Array.size_push, ih]

private theorem pairedTable_entry (w w' n j : ℕ) (hj : j ≤ n) :
    (pairedTable w w' n)[j]! = (pairedTable w w' j)[j]! := by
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
      suffices (pairedTable w w' (n+1))[j]! = (pairedTable w w' n)[j]! from this.trans (ih hle)
      cases n with
      | zero =>
        have : j = 0 := by omega
        subst j
        rfl
      | succ n =>
        have hlt : j < (pairedTable w w' (n+1)).size := by rw [pairedTable_size]; omega
        change (pairedTable w w' (n+2))[j]! = (pairedTable w w' (n+1))[j]!
        simp only [getElem!_def]
        rw [pairedTable.eq_3, Array.getElem?_push_lt hlt]
        rw [getElem?_pos (pairedTable w w' (n+1)) j hlt]

private theorem pairedTable_last (w w' n : ℕ) :
    (pairedTable w w' (n+2))[n+2]! =
      distinctPairs (pairedCandidates (pairedTable w w' (n+1)) n) := by
  rw [pairedTable.eq_3]
  simp only [getElem!_def, Array.getElem?_push, pairedTable_size, if_true]

private theorem PairedPatterns.positive {w w' n : ℕ} {pair : WordPair}
    (h : PairedPatterns w w' n pair) : 0 < n := by
  induction h with
  | block => decide
  | join _ _ _ hl hr => omega

private theorem PairedPatterns.decompose {w w' n : ℕ} {pair : WordPair}
    (h : PairedPatterns w w' n pair) :
    (n = 1 ∧ pair = (List.replicate w 0, List.replicate w' 0)) ∨
      ∃ i j, 0 < i ∧ 0 < j ∧ i+j = n ∧ ∃ left right,
        PairedPatterns w w' i left ∧ PairedPatterns w w' j right ∧
          pair ∈ joinPatternPairs i j left right := by
  cases h with
  | block => exact Or.inl ⟨rfl, rfl⟩
  | join hl hr hm => exact Or.inr ⟨_, _, hl.positive, hr.positive, rfl, _, _, hl, hr, hm⟩

theorem mem_pairedTable (w w' n : ℕ) (pair : WordPair) :
    pair ∈ (pairedTable w w' n)[n]! ↔ PairedPatterns w w' n pair := by
  induction n using Nat.strong_induction_on generalizing pair with
  | h n ih =>
    cases n with
    | zero =>
      constructor
      · intro h
        change pair ∈ [] at h
        simp at h
      · intro h
        exact (Nat.lt_irrefl 0 h.positive).elim
    | succ n =>
      cases n with
      | zero =>
        change pair ∈ [_] ↔ _
        constructor
        · intro h
          rw [List.mem_singleton.mp h]
          exact .block
        · intro h
          rcases h.decompose with ⟨_, hp⟩ | ⟨i, j, hi, hj, he, _⟩
          · exact List.mem_singleton.mpr hp
          · omega
      | succ n =>
        change pair ∈ (pairedTable w w' (n+2))[n+2]! ↔ _
        rw [pairedTable_last, mem_distinctPairs]
        simp only [pairedCandidates, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨k, hk, left, hl, right, hr, hm⟩
          rw [pairedTable_entry w w' (n+1) (k+1) (by omega)] at hl
          rw [pairedTable_entry w w' (n+1) (n+2-(k+1)) (by omega)] at hr
          have hp := PairedPatterns.join ((ih (k+1) (by omega) left).mp hl)
            ((ih (n+2-(k+1)) (by omega) right).mp hr) hm
          rwa [show k+1+(n+2-(k+1)) = n+2 by omega] at hp
        · intro h
          rcases h.decompose with ⟨he, _⟩ | ⟨i, j, hi, hj, he, left, right, hl, hr, hm⟩
          · omega
          · have hi' : i-1+1 = i := by omega
            have hj' : n+2-i = j := by omega
            refine ⟨i-1, by omega, left, ?_, right, ?_, ?_⟩
            · rw [hi', pairedTable_entry w w' (n+1) i (by omega)]
              exact (ih i (by omega) left).mpr hl
            · rw [hi', hj', pairedTable_entry w w' (n+1) j (by omega)]
              exact (ih j (by omega) right).mpr hr
            · rwa [hi', hj']

theorem pairedTable_last_nodup (w w' n : ℕ) : ((pairedTable w w' n)[n]!).Nodup := by
  cases n with
  | zero => simp [pairedTable]
  | succ n =>
    cases n with
    | zero => simp [pairedTable]
    | succ n =>
      rw [pairedTable_last]
      exact distinctPairs_nodup _

def pairedNeighbors (w w' n : ℕ) (word : List ℕ) : List (List ℕ) :=
  (((pairedTable w w' n)[n]!).filter fun pair => pair.1 == word).map Prod.snd

theorem mem_pairedNeighbors (w w' n : ℕ) (word other : List ℕ) :
    other ∈ pairedNeighbors w w' n word ↔ PairedPatterns w w' n (word, other) := by
  simp only [pairedNeighbors, List.mem_map, List.mem_filter, mem_pairedTable, beq_iff_eq]
  constructor
  · rintro ⟨⟨left, right⟩, ⟨hp, hleft⟩, hright⟩
    cases hleft
    cases hright
    exact hp
  · intro h
    exact ⟨(word, other), ⟨h, rfl⟩, rfl⟩

theorem pairedNeighbors_nodup (w w' n : ℕ) (word : List ℕ) :
    (pairedNeighbors w w' n word).Nodup := by
  apply ((pairedTable_last_nodup w w' n).filter _).map_on
  intro left hl right hr he
  have h₁ := beq_iff_eq.mp (List.mem_filter.mp hl).2
  have h₂ := beq_iff_eq.mp (List.mem_filter.mp hr).2
  exact Prod.ext (h₁.trans h₂.symm) he

/-- Distinct projections of the paired row count the canonical words at both widths. -/
theorem pairedTable_projection_counts {w w' n : ℕ} (hw : 0 < w) (hw' : 0 < w') (hn : 0 < n) :
    let row := (pairedTable w w' n)[n]!
    ((distinctPatterns (row.map Prod.fst)).length, (distinctPatterns (row.map Prod.snd)).length) =
      (patternCount n w, patternCount n w') := by
  dsimp only
  apply Prod.ext
  · change (distinctPatterns (((pairedTable w w' n)[n]!).map Prod.fst)).length =
      ((patternTable w n)[n]!).length
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (distinctPatterns_nodup _)
      (patternTable_last_nodup w n)).mpr
    intro word
    rw [mem_distinctPatterns, mem_patternTable hw n hn, ← pairedPatterns_left hw hw']
    constructor
    · intro h
      obtain ⟨⟨left, right⟩, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨right, (mem_pairedTable w w' n _).mp hp⟩
    · rintro ⟨other, h⟩
      exact List.mem_map.mpr ⟨(word, other), (mem_pairedTable w w' n _).mpr h, rfl⟩
  · change (distinctPatterns (((pairedTable w w' n)[n]!).map Prod.snd)).length =
      ((patternTable w' n)[n]!).length
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (distinctPatterns_nodup _)
      (patternTable_last_nodup w' n)).mpr
    intro word
    rw [mem_distinctPatterns, mem_patternTable hw' n hn, ← pairedPatterns_right hw hw']
    constructor
    · intro h
      obtain ⟨⟨left, right⟩, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨left, (mem_pairedTable w w' n _).mp hp⟩
    · rintro ⟨other, h⟩
      exact List.mem_map.mpr ⟨(other, word), (mem_pairedTable w w' n _).mpr h, rfl⟩

end A394819

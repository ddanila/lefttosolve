import FaroPackedJoin
import FaroTable

namespace A394819

private theorem packedJoinTable_size (width n : ℕ) : (packedJoinTable width n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (packedJoinTable width (n+2)).size = n+2+1
      rw [packedJoinTable, Array.size_push, ih]

private theorem packedJoinTable_entry (width n j : ℕ) (hj : j ≤ n) :
    (packedJoinTable width n)[j]! = (packedJoinTable width j)[j]! := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rfl
    · have hj' : j ≤ n := by omega
      apply Eq.trans _ (ih hj')
      cases n with
      | zero =>
        have : j = 0 := by omega
        subst j
        rfl
      | succ n =>
        have hlt : j < (packedJoinTable width (n+1)).size := by
          rw [packedJoinTable_size]
          omega
        change (packedJoinTable width (n+2))[j]! = (packedJoinTable width (n+1))[j]!
        simp only [getElem!_def]
        rw [packedJoinTable.eq_3, Array.getElem?_push_lt hlt]
        rw [getElem?_pos (packedJoinTable width (n+1)) j hlt]

private def packedCandidates (previous : Array (List ℕ)) (n width : ℕ) : List ℕ :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    previous[i]!.flatMap fun left =>
      previous[j]!.flatMap fun right => packedJoin width i j left right

private def collectKeys (keys : List ℕ) : Std.TreeSet ℕ :=
  keys.foldl (fun seen key => seen.insert key) {}

private theorem packedJoinTable_last (width n : ℕ) :
    (packedJoinTable width (n+2))[n+2]! =
      (collectKeys (packedCandidates (packedJoinTable width (n+1)) n width)).toList := by
  rw [packedJoinTable.eq_3]
  simp only [getElem!_def, Array.getElem?_push, packedJoinTable_size, if_true,
    collectKeys, packedCandidates, List.foldl_flatMap]

private theorem mem_collectKeys (keys : List ℕ) (key : ℕ) :
    key ∈ (collectKeys keys).toList ↔ key ∈ keys := by
  have h (rest : List ℕ) (seen : Std.TreeSet ℕ) :
      key ∈ rest.foldl (fun s k => s.insert k) seen ↔ key ∈ seen ∨ key ∈ rest := by
    induction rest generalizing seen with
    | nil => simp
    | cons head tail ih =>
      rw [List.foldl_cons, ih, Std.TreeSet.mem_insert]
      simp only [List.mem_cons]
      aesop
  simpa [collectKeys] using h keys {}

private theorem packWord_replicate_zero (width : ℕ) : packWord (List.replicate width 0) = 0 := by
  induction width with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, packWord, ih]

private theorem packedJoin_of_full {i j width : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ 16)
    {left right : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) :
    packedJoin width i j (packWord left) (packWord right) =
      (joinPatterns i j left right).map packWord :=
  packedJoin_eq width i j hw hi hj left right (fullLabelWords_length hw hl.1)
    (fullLabelWords_length hw hr.1)
    (fun _ ha => by have := generated_label_lt hw hl.1.1 ha; omega)
    (fun _ ha => by have := generated_label_lt hw hr.1.1 ha; omega)

theorem mem_packedJoinTable {width : ℕ} (hw : 0 < width) (n : ℕ) (hn : 0 < n) (hb : n ≤ 16)
    (key : ℕ) :
    key ∈ (packedJoinTable width n)[n]! ↔
      ∃ word ∈ canonicalFullWords n width, packWord word = key := by
  induction n using Nat.strong_induction_on generalizing key with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        change key ∈ [0] ↔ _
        constructor
        · intro h
          rw [List.mem_singleton.mp h]
          exact ⟨_, singleBlock_canonicalFullWords width, packWord_replicate_zero width⟩
        · rintro ⟨word, hf, hkey⟩
          rcases canonicalFullWords_decompose hw hf with ⟨_, he⟩ | ⟨i, j, hi, hj, he, _⟩
          · rw [he, packWord_replicate_zero] at hkey
            exact List.mem_singleton.mpr hkey.symm
          · omega
      | succ n =>
        change key ∈ (packedJoinTable width (n+2))[n+2]! ↔ _
        rw [packedJoinTable_last, mem_collectKeys]
        simp only [packedCandidates, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨k, hk, lkey, hl, rkey, hr, hp⟩
          let i := k+1
          let j := n+2-i
          have hi : 0 < i := by dsimp [i]; omega
          have hj : 0 < j := by dsimp [i, j]; omega
          have he : i+j = n+2 := by dsimp [i, j]; omega
          change lkey ∈ (packedJoinTable width (n+1))[i]! at hl
          change rkey ∈ (packedJoinTable width (n+1))[j]! at hr
          change key ∈ packedJoin width i j lkey rkey at hp
          rw [packedJoinTable_entry width (n+1) i (by omega)] at hl
          rw [packedJoinTable_entry width (n+1) j (by omega)] at hr
          obtain ⟨left, hleft, rfl⟩ := (ih i (by omega) hi (by omega) lkey).mp hl
          obtain ⟨right, hright, rfl⟩ := (ih j (by omega) hj (by omega) rkey).mp hr
          rw [packedJoin_of_full hw hi hj (by omega) hleft hright] at hp
          obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hp
          exact ⟨word, he ▸ joinPatterns_canonicalFullWords hw hleft hright hword, rfl⟩
        · rintro ⟨word, hword, rfl⟩
          rcases canonicalFullWords_decompose hw hword with ⟨he, _⟩ |
            ⟨i, j, hi, hj, he, left, hl, right, hr, hm⟩
          · omega
          · have hi' : i-1+1 = i := by omega
            have hj' : n+2-i = j := by omega
            refine ⟨i-1, by omega, packWord left, ?_, packWord right, ?_, ?_⟩
            · rw [hi', packedJoinTable_entry width (n+1) i (by omega)]
              exact (ih i (by omega) hi (by omega) _).mpr ⟨left, hl, rfl⟩
            · rw [hi', hj', packedJoinTable_entry width (n+1) j (by omega)]
              exact (ih j (by omega) hj (by omega) _).mpr ⟨right, hr, rfl⟩
            · rw [hi', hj', packedJoin_of_full hw hi hj (by omega) hl hr]
              exact List.mem_map_of_mem hm

private theorem packedJoinTable_nodup (width n : ℕ) :
    ((packedJoinTable width n)[n]!).Nodup := by
  cases n with
  | zero => simp [packedJoinTable]
  | succ n =>
    cases n with
    | zero => simp [packedJoinTable]
    | succ n =>
      rw [packedJoinTable_last]
      exact Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))

/-- The packed computation counts exactly the canonical words. -/
theorem packedJoinCount_eq_patternCount {n width : ℕ}
    (hw : 0 < width) (hn : 0 < n) (hb : n ≤ 16) :
    packedJoinCount n width = patternCount n width := by
  let row := (patternTable width n)[n]!
  have hnodup : (row.map packWord).Nodup := by
    apply (patternTable_last_nodup width n).map_on
    intro left hl right hr he
    have hl' := (mem_patternTable hw n hn left).mp hl
    have hr' := (mem_patternTable hw n hn right).mp hr
    exact packWord_injective_of_length
      (fun _ ha => Nat.lt_of_lt_of_le (generated_label_lt hw hl'.1.1 ha) hb)
      (fun _ ha => Nat.lt_of_lt_of_le (generated_label_lt hw hr'.1.1 ha) hb)
      ((fullLabelWords_length hw hl'.1).trans (fullLabelWords_length hw hr'.1).symm) he
  have hp : ((packedJoinTable width n)[n]!).Perm (row.map packWord) := by
    apply (List.perm_ext_iff_of_nodup (packedJoinTable_nodup width n) hnodup).mpr
    intro key
    rw [mem_packedJoinTable hw n hn hb, List.mem_map]
    exact exists_congr fun word => and_congr_left' (mem_patternTable hw n hn word).symm
  have he := hp.length_eq
  rw [List.length_map] at he
  exact he

/-- Equality of the two concrete packed counts contradicts strict growth
in the proposed statement. -/
theorem refute_pending_statement (he : packedJoinCount 9 6 = packedJoinCount 9 7) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  have h6 : packedJoinCount 9 6 = patternCount 9 6 :=
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)
  have h7 : packedJoinCount 9 7 = patternCount 9 7 :=
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)
  have hc : OMA.S_oeis_a394819.permutationCount 9 6 =
      OMA.S_oeis_a394819.permutationCount 9 7 := by
    rw [permutationCount_eq_patternCount (by decide) (by decide),
      permutationCount_eq_patternCount (by decide) (by decide), ← h6, ← h7, he]
  intro h
  have hlt := h.1 9 6 (by decide) (by decide)
  apply lt_irrefl (OMA.S_oeis_a394819.permutationCount 9 7)
  simpa only [show (6 : ℕ) + 1 = 7 by decide, hc] using hlt

end A394819

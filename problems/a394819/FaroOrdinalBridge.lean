import FaroJoinOrdinals
import FaroPackedTableProof

namespace A394819

private theorem packedCandidates_subset_ordinals_of_childRows (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 → previous[b]! ⊆ (rows[b]!).toList) :
    packedCandidates previous n width ⊆
      (List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
        (packedJoinAtOrdinal width (n+2) rows) := by
  intro key member
  simp only [packedCandidates, List.mem_flatMap, List.mem_range] at member
  obtain ⟨k, hk, left, hl, right, hr, hj⟩ := member
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp (included (k+1) (by omega) (by omega) hl)
  obtain ⟨j, hj', hrj⟩ := List.mem_iff_getElem.mp (included (n+2-(k+1)) (by omega) (by omega) hr)
  obtain ⟨op, hop, hkey⟩ := List.mem_iff_getElem.mp hj
  have leftIndex : i < rows[1+k]!.size := by simpa [Nat.add_comm] using hi
  have rightIndex : j < rows[n+2-(1+k)]!.size := by simpa [Nat.add_comm 1 k] using hj'
  rw [packedJoin_length_eq_stride] at hop
  obtain ⟨ordinal, bound, same⟩ :=
    packedJoinAtOrdinal_contains width (n+2) rows k i j op (by omega) leftIndex rightIndex
      (by simpa [Nat.add_comm 1 k] using hop)
  refine List.mem_map.mpr ⟨ordinal, List.mem_range.mpr (by simpa using bound), ?_⟩
  have left_eq : (rows[k+1]!)[i]! = left := by
    rw [getElem!_pos _ _ (by simpa using hi), ← Array.getElem_toList]
    exact hli
  have right_eq : (rows[n+2-(k+1)]!)[j]! = right := by
    rw [getElem!_pos _ _ (by simpa using hj'), ← Array.getElem_toList]
    exact hrj
  rw [same, Nat.add_comm 1 k, left_eq, right_eq, getElem!_pos _ _]
  · exact hkey

theorem packedCandidates_subset_ordinals (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, previous[b]! ⊆ (rows[b]!).toList) :
    packedCandidates previous n width ⊆
      (List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
        (packedJoinAtOrdinal width (n+2) rows) :=
  packedCandidates_subset_ordinals_of_childRows previous rows n width (fun b _ _ => included b)

private theorem ordinals_subset_packedCandidates (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (sound : ∀ b : Nat, 0 < b → b ≤ n+1 → (rows[b]!).toList ⊆ previous[b]!) :
    ((List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
      (packedJoinAtOrdinal width (n+2) rows)) ⊆ packedCandidates previous n width := by
  intro key member
  obtain ⟨rank, hRank, rfl⟩ := List.mem_map.mp member
  obtain ⟨k, hk, left, hl, right, hr, hjoin⟩ :=
    packedJoinAtOrdinal_mem width (n+2) rows rank (by simpa using List.mem_range.mp hRank)
  simp only [packedCandidates, List.mem_flatMap, List.mem_range]
  rw [Nat.add_comm 1 k] at hl hr hjoin
  exact ⟨k, by omega, left, sound _ (by omega) (by omega) hl,
    right, sound _ (by omega) (by omega) hr, hjoin⟩

theorem mem_packedCandidates_iff_ordinals_of_childRows (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 → (key ∈ previous[b]! ↔ key ∈ (rows[b]!).toList))
    (key : Nat) :
    key ∈ packedCandidates previous n width ↔
      key ∈ (List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
        (packedJoinAtOrdinal width (n+2) rows) :=
  ⟨fun member => packedCandidates_subset_ordinals_of_childRows previous rows n width
      (fun b hlo hhi _ h => (sameRows b _ hlo hhi).mp h) member,
    fun member => ordinals_subset_packedCandidates previous rows n width
      (fun b hlo hhi _ h => (sameRows b _ hlo hhi).mpr h) member⟩

theorem mem_packedCandidates_iff_ordinals (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, key ∈ previous[b]! ↔ key ∈ (rows[b]!).toList)
    (key : Nat) :
    key ∈ packedCandidates previous n width ↔
      key ∈ (List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
        (packedJoinAtOrdinal width (n+2) rows) :=
  mem_packedCandidates_iff_ordinals_of_childRows previous rows n width
    (fun b value _ _ => sameRows b value) key

/-- Count a full packed row from a complete ordinal certificate whose
representatives generate distinct keys. -/
theorem packedJoinCount_of_ordinal_certificate
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 →
      (key ∈ (packedJoinTable width (n+1))[b]! ↔ key ∈ (rows[b]!).toList))
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (complete : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.fst)) =
      2^(packedJoinSplitOffset (n+2) rows 1 (n+1)) - 1)
    (closed : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.snd)) =
      joinOrdinalMask representatives)
    (distinct : (representatives.map (packedJoinAtOrdinal width (n+2) rows)).Nodup) :
    packedJoinCount (n+2) width = representatives.length := by
  let count := packedJoinSplitOffset (n+2) rows 1 (n+1)
  let join := packedJoinAtOrdinal width (n+2) rows
  obtain ⟨partition, targets, bounded⟩ :=
    joinOrdinalPartition_of_masks count representatives duplicates complete closed
  rw [packedJoinCount, packedJoinTable_last]
  have unique : (collectKeys (packedCandidates (packedJoinTable width (n+1)) n width)).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))
  have perm : (collectKeys (packedCandidates (packedJoinTable width (n+1)) n width)).toList.Perm
      (representatives.map join) := by
    apply (List.perm_ext_iff_of_nodup unique distinct).mpr
    intro key
    rw [mem_collectKeys, mem_packedCandidates_iff_ordinals_of_childRows _ rows n width sameRows]
    exact mem_joinOrdinalRange_iff join count representatives duplicates checked partition targets bounded key
  exact perm.length_eq.trans (List.length_map join)

/-- Count a row from checked chunks of representatives and duplicate witnesses. -/
theorem packedJoinCount_of_ordinal_chunks
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 →
      (key ∈ (packedJoinTable width (n+1))[b]! ↔ key ∈ (rows[b]!).toList))
    (eval : Nat → Nat) (evalEq : ∀ ordinal, eval ordinal = packedJoinAtOrdinal width (n+2) rows ordinal)
    (reps : List (List Nat)) (duplicates : List (List (Nat × Nat)))
    (sizes : ∀ chunk ∈ reps, 1 < chunk.length)
    (ordered : ∀ chunk ∈ reps,
      (chunk.map (fun ordinal => packedLexKey ((n+2)*width) (eval ordinal))).IsChain (· < ·))
    (overlap : reps.IsChain (fun first next => first.getLast? = next.head?))
    (checked : ∀ chunk ∈ duplicates, checkDuplicateJoinOrdinals eval chunk = true)
    (complete : (joinOrdinalMask reps.flatten ||| joinOrdinalMask (duplicates.flatten.map Prod.fst)) =
      2^(packedJoinSplitOffset (n+2) rows 1 (n+1)) - 1)
    (closed : (joinOrdinalMask reps.flatten ||| joinOrdinalMask (duplicates.flatten.map Prod.snd)) =
      joinOrdinalMask reps.flatten) :
    packedJoinCount (n+2) width = (mergeOverlappingJoinChunks reps).length := by
  have evalEq' : eval = packedJoinAtOrdinal width (n+2) rows := funext evalEq
  subst eval
  apply packedJoinCount_of_ordinal_certificate rows n width sameRows
    (mergeOverlappingJoinChunks reps) duplicates.flatten
  · exact checkDuplicateJoinOrdinals_flatten _ _ checked
  · simpa only [joinOrdinalMask_mergeOverlappingJoinChunks reps sizes overlap] using complete
  · simpa only [joinOrdinalMask_mergeOverlappingJoinChunks reps sizes overlap] using closed
  · apply List.Nodup.of_map (packedLexKey ((n+2)*width))
    rw [List.map_map]
    exact (List.isChain_iff_pairwise.mp
      (chain_mergeOverlappingJoinChunks _ reps sizes ordered overlap)).nodup

/-- Every decoded representative gives a genuine output if its child
rows are sound and its ordinal is in range. -/
theorem ordinalRepresentatives_subset_packedRow
    (rows : Array (Array Nat)) (n width : Nat)
    (sound : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (rows[b]!).toList ⊆ (packedJoinTable width (n+1))[b]!)
    (representatives : List Nat)
    (bounded : representatives ⊆ List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))) :
    representatives.map (packedJoinAtOrdinal width (n+2) rows) ⊆
      (packedJoinTable width (n+2))[n+2]! := by
  intro key member
  obtain ⟨ordinal, selected, rfl⟩ := List.mem_map.mp member
  rw [packedJoinTable_last, mem_collectKeys]
  exact ordinals_subset_packedCandidates _ rows n width sound (List.mem_map_of_mem (bounded selected))

/-- In-range ordinals certify that every recursively decoded key is genuine. -/
theorem ordinalEncodedRows_sound (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (base : ordinalEncodedRowSize fields 1 = 1)
    (valid : ∀ blocks, 1 < blocks → blocks ≤ limit →
      decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2 ⊆
        List.range (packedJoinSplitOffset blocks (ordinalEncodedRows width fields) 1 (blocks-1))) :
    ∀ blocks, 0 < blocks → blocks ≤ limit →
      ((ordinalEncodedRows width fields)[blocks]!).toList ⊆ (packedJoinTable width blocks)[blocks]! := by
  intro blocks
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro positive bounded
    rw [ordinalEncodedRows_entry, List.toList_toArray]
    cases blocks with
    | zero => omega
    | succ blocks =>
      cases blocks with
      | zero =>
        simp [ordinalEncodedRow, ordinalEncodedKeyAt, base, packedJoinTable]
      | succ n =>
        let row := fields[n+2]!
        have decodeEq := ordinalEncodedRow_eq width fields (n+2) (by omega)
          row.1 row.2.1 row.2.2 (by rfl)
        rw [decodeEq]
        have evaluate :
            packedJoinAtOrdinalWith width (n+2) (ordinalEncodedRowSize fields)
              (ordinalEncodedKeyAt width fields (n+2-1)) =
              packedJoinAtOrdinal width (n+2) (ordinalEncodedRows width fields) := by
          funext ordinal
          exact packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by omega)
        rw [evaluate]
        apply ordinalRepresentatives_subset_packedRow _ n width
        · intro child hlo hhi key member
          have childBound : child ≤ limit := by omega
          rw [packedJoinTable_entry width (n+1) child hhi]
          exact ih child (by omega) hlo childBound member
        · simpa only [row, show n+2-1 = n+1 by omega] using valid (n+2) (by omega) bounded

theorem le_packedJoinCount_of_sound_ordinals
    (rows : Array (Array Nat)) (n width : Nat)
    (sound : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (rows[b]!).toList ⊆ (packedJoinTable width (n+1))[b]!)
    (representatives : List Nat)
    (bounded : representatives ⊆ List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)))
    (distinct : (representatives.map (packedJoinAtOrdinal width (n+2) rows)).Nodup) :
    representatives.length ≤ packedJoinCount (n+2) width := by
  rw [← List.length_map (packedJoinAtOrdinal width (n+2) rows), packedJoinCount]
  exact distinct.length_le_of_subset (ordinalRepresentatives_subset_packedRow rows n width
    sound representatives bounded)

theorem le_packedJoinCount_of_distinct_ordinals
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 →
      (key ∈ (packedJoinTable width (n+1))[b]! ↔ key ∈ (rows[b]!).toList))
    (representatives : List Nat)
    (bounded : representatives ⊆ List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)))
    (distinct : (representatives.map (packedJoinAtOrdinal width (n+2) rows)).Nodup) :
    representatives.length ≤ packedJoinCount (n+2) width :=
  le_packedJoinCount_of_sound_ordinals rows n width
    (fun b lo hi key member => (sameRows b key lo hi).mpr member) representatives bounded distinct

theorem packedRow_subset_ordinalRepresentatives
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (packedJoinTable width (n+1))[b]! ⊆ (rows[b]!).toList)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (partition : List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)) ⊆
      representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    (packedJoinTable width (n+2))[n+2]! ⊆
      representatives.map (packedJoinAtOrdinal width (n+2) rows) := by
  intro key member
  rw [packedJoinTable_last, mem_collectKeys] at member
  exact joinOrdinalRange_subset _ _ representatives duplicates checked partition targets
    (packedCandidates_subset_ordinals_of_childRows _ rows n width included member)

private theorem packedJoinCount_le_of_ordinal_partition
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (packedJoinTable width (n+1))[b]! ⊆ (rows[b]!).toList)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (partition : List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)) ⊆
      representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    packedJoinCount (n+2) width ≤ representatives.length := by
  rw [← List.length_map (packedJoinAtOrdinal width (n+2) rows), packedJoinCount]
  apply (packedJoinTable_nodup width (n+2)).length_le_of_subset
  exact packedRow_subset_ordinalRepresentatives rows n width included
    representatives duplicates checked partition targets

/-- A checked duplicate partition at each row certifies recursive coverage. -/
theorem ordinalEncodedRows_cover (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (base : ordinalEncodedRowSize fields 1 = 1)
    (duplicates : Nat → List (Nat × Nat))
    (checked : ∀ blocks, 1 < blocks → blocks ≤ limit →
      checkDuplicateJoinOrdinals
        (packedJoinAtOrdinal width blocks (ordinalEncodedRows width fields)) (duplicates blocks) = true)
    (partition : ∀ blocks, 1 < blocks → blocks ≤ limit →
      List.range (packedJoinSplitOffset blocks (ordinalEncodedRows width fields) 1 (blocks-1)) ⊆
        decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2 ++
          (duplicates blocks).map Prod.fst)
    (targets : ∀ blocks, 1 < blocks → blocks ≤ limit →
      (duplicates blocks).map Prod.snd ⊆
        decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2) :
    ∀ blocks, 0 < blocks → blocks ≤ limit →
      (packedJoinTable width blocks)[blocks]! ⊆ ((ordinalEncodedRows width fields)[blocks]!).toList := by
  intro blocks
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro positive bounded
    rw [ordinalEncodedRows_entry, List.toList_toArray]
    cases blocks with
    | zero => omega
    | succ blocks =>
      cases blocks with
      | zero =>
        simp [ordinalEncodedRow, ordinalEncodedKeyAt, base, packedJoinTable]
      | succ n =>
        let row := fields[n+2]!
        rw [ordinalEncodedRow_eq width fields (n+2) (by omega)
          row.1 row.2.1 row.2.2 (by rfl)]
        have evaluate :
            packedJoinAtOrdinalWith width (n+2) (ordinalEncodedRowSize fields)
              (ordinalEncodedKeyAt width fields (n+2-1)) =
              packedJoinAtOrdinal width (n+2) (ordinalEncodedRows width fields) := by
          funext ordinal
          exact packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by omega)
        rw [evaluate]
        refine packedRow_subset_ordinalRepresentatives _ n width ?_ _ (duplicates (n+2)) ?_ ?_ ?_
        · intro child hlo hhi key member
          have childBound : child ≤ limit := by omega
          rw [packedJoinTable_entry width (n+1) child hhi] at member
          exact ih child (by omega) hlo childBound member
        · exact checked (n+2) (by omega) bounded
        · simpa only [row, show n+2-1 = n+1 by omega] using partition (n+2) (by omega) bounded
        · exact targets (n+2) (by omega) bounded

theorem packedJoinCount_le_of_ordinal_cover
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 →
      (key ∈ (packedJoinTable width (n+1))[b]! ↔ key ∈ (rows[b]!).toList))
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (complete : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.fst)) =
      2^(packedJoinSplitOffset (n+2) rows 1 (n+1)) - 1)
    (closed : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.snd)) =
      joinOrdinalMask representatives) :
    packedJoinCount (n+2) width ≤ representatives.length := by
  let count := packedJoinSplitOffset (n+2) rows 1 (n+1)
  obtain ⟨partition, targets, _⟩ :=
    joinOrdinalPartition_of_masks count representatives duplicates complete closed
  exact packedJoinCount_le_of_ordinal_partition rows n width
    (fun b lo hi key member => (sameRows b key lo hi).mp member) representatives duplicates checked partition targets

/-- Removing checked duplicate sources leaves a cover if every target
is in range and is itself retained. -/
theorem packedJoinCount_le_of_duplicate_targets_of_covering_children
    (rows : Array (Array Nat)) (n width mask : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (packedJoinTable width (n+1))[b]! ⊆ (rows[b]!).toList)
    (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (sources : joinOrdinalMask (duplicates.map Prod.fst) = mask)
    (targets : ∀ target ∈ duplicates.map Prod.snd,
      target < packedJoinSplitOffset (n+2) rows 1 (n+1) ∧ mask.testBit target = false) :
    packedJoinCount (n+2) width ≤
      ((List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).filter
        (fun ordinal => !mask.testBit ordinal)).length := by
  let count := packedJoinSplitOffset (n+2) rows 1 (n+1)
  let reps := (List.range count).filter (fun ordinal => !mask.testBit ordinal)
  have cover : List.range count ⊆ reps ++ duplicates.map Prod.fst := by
    intro ordinal inRange
    rw [List.mem_append]
    cases h : mask.testBit ordinal with
    | false => exact Or.inl (List.mem_filter.mpr ⟨inRange, by simp [h]⟩)
    | true =>
      exact Or.inr ((testBit_joinOrdinalMask _ ordinal).mp (sources.symm ▸ h))
  have retained : duplicates.map Prod.snd ⊆ reps := by
    intro target member
    obtain ⟨bounded, available⟩ := targets target member
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bounded, by simp [available]⟩
  exact packedJoinCount_le_of_ordinal_partition rows n width included
    reps duplicates checked cover retained

theorem packedJoinCount_le_of_duplicate_targets
    (rows : Array (Array Nat)) (n width mask : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 →
      (key ∈ (packedJoinTable width (n+1))[b]! ↔ key ∈ (rows[b]!).toList))
    (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (sources : joinOrdinalMask (duplicates.map Prod.fst) = mask)
    (targets : ∀ target ∈ duplicates.map Prod.snd,
      target < packedJoinSplitOffset (n+2) rows 1 (n+1) ∧ mask.testBit target = false) :
    packedJoinCount (n+2) width ≤
      ((List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).filter
        (fun ordinal => !mask.testBit ordinal)).length :=
  packedJoinCount_le_of_duplicate_targets_of_covering_children rows n width mask
    (fun b lo hi key member => (sameRows b key lo hi).mp member) duplicates checked sources targets

/-- Non-increase across widths six and seven already refutes the proposed conjunction. -/
theorem refute_pending_statement_of_le (hle : packedJoinCount 9 7 ≤ packedJoinCount 9 6) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  have h6 : packedJoinCount 9 6 = patternCount 9 6 :=
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)
  have h7 : packedJoinCount 9 7 = patternCount 9 7 :=
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)
  have counts : OMA.S_oeis_a394819.permutationCount 9 7 ≤
      OMA.S_oeis_a394819.permutationCount 9 6 := by
    rw [permutationCount_eq_patternCount (by decide) (by decide),
      permutationCount_eq_patternCount (by decide) (by decide), ← h6, ← h7]
    gcongr
  intro statement
  exact (not_lt_of_ge counts) (statement.1 9 6 (by decide) (by decide))

end A394819

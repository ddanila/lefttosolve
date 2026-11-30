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

theorem mem_packedCandidates_iff_ordinals_of_childRows (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (sameRows : ∀ b key : Nat, 0 < b → b ≤ n+1 → (key ∈ previous[b]! ↔ key ∈ (rows[b]!).toList))
    (key : Nat) :
    key ∈ packedCandidates previous n width ↔
      key ∈ (List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
        (packedJoinAtOrdinal width (n+2) rows) := by
  refine ⟨fun member => packedCandidates_subset_ordinals_of_childRows previous rows n width
    (fun b hlo hhi _ h => (sameRows b _ hlo hhi).mp h) member, ?_⟩
  intro member
  obtain ⟨rank, hRank, rfl⟩ := List.mem_map.mp member
  obtain ⟨k, hk, left, hl, right, hr, hjoin⟩ :=
    packedJoinAtOrdinal_mem width (n+2) rows rank (by simpa using List.mem_range.mp hRank)
  simp only [packedCandidates, List.mem_flatMap, List.mem_range]
  rw [Nat.add_comm 1 k] at hl hr hjoin
  exact ⟨k, by omega, left, (sameRows _ _ (by omega) (by omega)).mpr hl,
    right, (sameRows _ _ (by omega) (by omega)).mpr hr, hjoin⟩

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

end A394819

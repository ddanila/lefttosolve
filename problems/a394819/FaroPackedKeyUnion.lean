import FaroPackedRectangles

namespace A394819

private def mergeHead (x : ℕ) (mergeTail : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => x :: mergeTail []
  | y :: ys => if x ≤ y then x :: mergeTail (y :: ys) else y :: mergeHead x mergeTail ys

private def mergeKeys : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeHead x (mergeKeys xs) ys

private theorem mergeKeys_eq (left right : List ℕ) :
    mergeKeys left right = left.merge right (fun a b => decide (a ≤ b)) := by
  induction left generalizing right with
  | nil => simp [mergeKeys]
  | cons x xs ih =>
    induction right with
    | nil => simp [mergeKeys, mergeHead, ih]
    | cons y ys ihr =>
      by_cases h : x ≤ y
      · simp [mergeKeys, mergeHead, h, ih]
      · simpa [mergeKeys, mergeHead, List.merge.eq_3, h] using congrArg (List.cons y) ihr

private def mergeRound : List (List ℕ) → List (List ℕ)
  | x :: y :: tail => mergeKeys x y :: mergeRound tail
  | rows => rows

private theorem mergeRound_bound (rows : List (List ℕ)) :
    (mergeRound rows).length ≤ rows.length ∧
      (2 ≤ rows.length → (mergeRound rows).length < rows.length) := by
  induction rows using List.twoStepInduction with
  | nil => simp [mergeRound]
  | singleton x => simp [mergeRound]
  | cons_cons x y tail ih _ =>
    simp only [mergeRound, List.length_cons]
    constructor
    · omega
    · intro _
      omega

private theorem mergeRound_sorted (rows : List (List ℕ)) (hs : ∀ xs ∈ rows, xs.SortedLE) :
    ∀ xs ∈ mergeRound rows, xs.SortedLE := by
  induction rows using List.twoStepInduction with
  | nil => exact hs
  | singleton x => exact hs
  | cons_cons x y tail ih _ =>
    intro row hm
    simp only [mergeRound, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rw [mergeKeys_eq]
      apply List.Pairwise.sortedLE
      have hx := (hs x (by simp)).pairwise
      have hy := (hs y (by simp)).pairwise
      simpa only [decide_eq_true_eq] using
        (List.pairwise_merge (le := fun (a b : ℕ) => decide (a ≤ b))
          (by simp; exact fun _ _ _ => Nat.le_trans)
          (by simp [Nat.le_total]) x y
          (by simpa only [decide_eq_true_eq] using hx)
          (by simpa only [decide_eq_true_eq] using hy))
    · exact ih (fun xs h => hs xs (by simp [h])) row hm

private theorem mergeRound_mem (rows : List (List ℕ)) (key : ℕ) :
    key ∈ (mergeRound rows).flatten ↔ key ∈ rows.flatten := by
  induction rows using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y tail ih _ =>
    simp only [mergeRound, List.flatten_cons, List.mem_append, mergeKeys_eq, List.mem_merge,
      ih, or_assoc]

private def mergeRows : ℕ → List (List ℕ) → List ℕ
  | 0, rows => rows.flatten
  | _+1, [] => []
  | _+1, [row] => row
  | fuel+1, x :: y :: tail => mergeRows fuel (mergeRound (x :: y :: tail))

private theorem mergeRows_mem (fuel : ℕ) (rows : List (List ℕ)) (key : ℕ) :
    key ∈ mergeRows fuel rows ↔ key ∈ rows.flatten := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rcases rows with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · rfl
    · simp [mergeRows]
    · exact (ih _).trans (mergeRound_mem _ _)

private theorem mergeRows_sorted (fuel : ℕ) (rows : List (List ℕ))
    (hb : rows.length ≤ fuel+1) (hs : ∀ xs ∈ rows, xs.SortedLE) :
    (mergeRows fuel rows).SortedLE := by
  induction fuel generalizing rows with
  | zero =>
    rcases rows with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · exact List.sortedLE_iff_pairwise.mpr .nil
    · simpa [mergeRows] using hs x (by simp)
    · simp at hb
  | succ fuel ih =>
    rcases rows with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · exact List.sortedLE_iff_pairwise.mpr .nil
    · exact hs x (by simp)
    · have hlt := (mergeRound_bound (x :: y :: tail)).2 (by simp)
      exact ih _ (by omega) (mergeRound_sorted _ hs)

/-- Merge already sorted runs, then remove adjacent duplicates. -/
def sortedRectangleUnion (rows : List (List ℕ)) : List ℕ :=
  (mergeRows rows.length rows).destutter (· ≠ ·)

private theorem mem_destutter_ne {key head : ℕ} (keys : List ℕ) :
    key ∈ keys.destutter' (· ≠ ·) head ↔ key ∈ head :: keys := by
  induction keys generalizing head with
  | nil => simp
  | cons next rest ih =>
    by_cases h : head = next
    · subst next
      simp [ih]
    · simp [h, ih]

theorem mem_sortedRectangleUnion (rows : List (List ℕ)) (key : ℕ) :
    key ∈ sortedRectangleUnion rows ↔ key ∈ rows.flatten := by
  unfold sortedRectangleUnion
  have he := mergeRows_mem rows.length rows key
  cases hs : mergeRows rows.length rows with
  | nil => simpa [hs] using he
  | cons head tail =>
    rw [hs] at he
    exact (mem_destutter_ne tail).trans he

theorem mem_sortedRectangleUnion_of_checked
    (chunks : Array (List (List ℕ))) (n width : ℕ)
    (previous : Array (List ℕ)) (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles)
    (key : ℕ) :
    key ∈ sortedRectangleUnion rectangles ↔ key ∈ packedCandidates previous n width := by
  rw [mem_sortedRectangleUnion, ← hrect]
  exact mem_packedRectangles chunks n width key previous hprevious

private theorem chain_lt_of_le_ne {keys : List ℕ} (hle : keys.IsChain (· ≤ ·))
    (hne : keys.IsChain (· ≠ ·)) : keys.IsChain (· < ·) := by
  induction keys with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .singleton _
    | cons y ys =>
      rw [List.isChain_cons_cons] at hle hne ⊢
      exact ⟨lt_of_le_of_ne hle.1 hne.1, ih hle.2 hne.2⟩

theorem sortedRectangleUnion_nodup (rows : List (List ℕ))
    (hs : ∀ xs ∈ rows, xs.SortedLE) : (sortedRectangleUnion rows).Nodup := by
  let merged := mergeRows rows.length rows
  have hm : merged.SortedLE := mergeRows_sorted _ _ (by omega) hs
  have hle : (merged.destutter (· ≠ ·)).SortedLE :=
    (hm.pairwise.sublist (List.destutter_sublist (· ≠ ·) merged)).sortedLE
  apply List.SortedLT.nodup
  exact (chain_lt_of_le_ne hle.isChain (List.isChain_destutter (· ≠ ·) merged)).sortedLT

theorem sortedRectangleUnion_length (rows : List (List ℕ))
    (hs : ∀ xs ∈ rows, xs.SortedLE) :
    (sortedRectangleUnion rows).length = (collectKeys rows.flatten).toList.length := by
  have hnd : (collectKeys rows.flatten).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (sortedRectangleUnion_nodup rows hs) hnd).mpr
  intro key
  rw [mem_sortedRectangleUnion, mem_collectKeys]

theorem packedRectangles_sorted (chunks : Array (List (List ℕ))) (width n : ℕ)
    (keys : List ℕ) (hm : keys ∈ packedRectangles chunks n width) : keys.SortedLE := by
  simp only [packedRectangles, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hm
  unfold packedRectangle
  exact (Std.TreeSet.ordered_toList.imp fun h => (Nat.compare_eq_lt.mp h).le).sortedLE

theorem packedJoinCount_eq_sortedRectangles (chunks : Array (List (List ℕ)))
    (width n : ℕ) (previous : Array (List ℕ))
    (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (hrows : ∀ i key : ℕ, key ∈ (packedJoinTable width (n+1))[i]! ↔ key ∈ previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles) :
    packedJoinCount (n+2) width = (sortedRectangleUnion rectangles).length := by
  have hs (xs : List ℕ) (hm : xs ∈ rectangles) : xs.SortedLE :=
    packedRectangles_sorted chunks width n xs (hrect.symm ▸ hm)
  rw [packedJoinCount_eq_rectangleBuckets chunks width n 1 (by decide) previous hprevious
    hrows rectangles hrect, Finset.sum_range_one, sortedRectangleUnion_length rectangles hs]
  have hf : (rectangles.flatten.filter fun key => key % 1 == 0) = rectangles.flatten :=
    List.filter_eq_self.mpr fun _ _ => by simp [Nat.mod_one]
  rw [checkpointBucket, hf]

/-- Restrict each sorted run before merging, reducing the size of an individual check. -/
def sortedRectangleBucket (rows : List (List ℕ)) (modulus bucket : ℕ) : List ℕ :=
  sortedRectangleUnion (rows.map (List.filter fun key => key % modulus == bucket))

theorem sortedRectangleBucket_length (rows : List (List ℕ))
    (hs : ∀ xs ∈ rows, xs.SortedLE) (modulus bucket : ℕ) :
    (sortedRectangleBucket rows modulus bucket).length =
      (checkpointBucket rows.flatten modulus bucket).length := by
  have hsorted (xs : List ℕ)
      (hm : xs ∈ rows.map (List.filter fun key => key % modulus == bucket)) : xs.SortedLE := by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
    exact ((hs row hrow).pairwise.sublist List.filter_sublist).sortedLE
  rw [sortedRectangleBucket, sortedRectangleUnion_length _ hsorted, checkpointBucket]
  rw [List.filter_flatten]

theorem packedJoinCount_eq_sortedRectangleBuckets (chunks : Array (List (List ℕ)))
    (width n modulus : ℕ) (hm : 0 < modulus) (previous : Array (List ℕ))
    (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (hrows : ∀ i key : ℕ, key ∈ (packedJoinTable width (n+1))[i]! ↔ key ∈ previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles) :
    packedJoinCount (n+2) width =
      ∑ bucket ∈ Finset.range modulus, (sortedRectangleBucket rectangles modulus bucket).length := by
  have hs (xs : List ℕ) (hm : xs ∈ rectangles) : xs.SortedLE :=
    packedRectangles_sorted chunks width n xs (hrect.symm ▸ hm)
  rw [packedJoinCount_eq_rectangleBuckets chunks width n modulus hm previous hprevious hrows
    rectangles hrect]
  apply Finset.sum_congr rfl
  intro bucket _
  exact (sortedRectangleBucket_length rectangles hs modulus bucket).symm

/-- Emit just one residue class of a rectangle, in sorted key order. -/
def packedRectangleResidue (width i j modulus bucket : ℕ) (left right : List ℕ) : List ℕ :=
  (insertPackedBatch width i j modulus bucket left right {}).toList

theorem packedRectangleResidue_eq_filter (width i j modulus bucket : ℕ)
    (left right : List ℕ) :
    packedRectangleResidue width i j modulus bucket left right =
      (packedRectangle width i j left right).filter (fun key => key % modulus == bucket) := by
  have sorted (s : Std.TreeSet ℕ) : s.toList.Pairwise (· < ·) :=
    (Std.TreeSet.ordered_toList (t := s)).imp fun h => Nat.compare_eq_lt.mp h
  have ha := sorted (insertPackedBatch width i j modulus bucket left right {})
  have hb := (sorted (insertPackedBatch width i j 1 0 left right {})).filter (fun key => key % modulus == bucket)
  apply List.Perm.eq_of_pairwise' ha hb
  apply (List.perm_ext_iff_of_nodup ha.sortedLT.nodup hb.sortedLT.nodup).mpr
  intro key
  change key ∈ (insertPackedBatch width i j modulus bucket left right {}).toList ↔
    key ∈ (packedRectangle width i j left right).filter (fun key => key % modulus == bucket)
  rw [Std.TreeSet.mem_toList, mem_insertPackedBatch,
    List.mem_filter, mem_packedRectangle]
  simp only [Std.TreeSet.not_mem_emptyc, false_or, beq_iff_eq]
  constructor
  · rintro ⟨l, hl, r, hr, hm, hmod⟩
    exact ⟨⟨l,hl,r,hr,hm⟩, hmod⟩
  · rintro ⟨⟨l,hl,r,hr,hm⟩, hmod⟩
    exact ⟨l,hl,r,hr,hm,hmod⟩

def packedRectanglesResidue (chunks : Array (List (List ℕ)))
    (n width modulus bucket : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    chunks[i]!.flatMap fun left =>
      chunks[j]!.map fun right => packedRectangleResidue width i j modulus bucket left right

theorem packedRectanglesResidue_eq (chunks : Array (List (List ℕ)))
    (n width modulus bucket : ℕ) :
    packedRectanglesResidue chunks n width modulus bucket =
      (packedRectangles chunks n width).map (List.filter fun key => key % modulus == bucket) := by
  simp only [packedRectanglesResidue, packedRectangles, packedRectangleResidue_eq_filter,
    List.map_flatMap, List.map_map, Function.comp_def]

theorem packedJoinCount_eq_certifiedResidues (chunks : Array (List (List ℕ)))
    (width n modulus : ℕ) (hm : 0 < modulus) (previous : Array (List ℕ))
    (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (hrows : ∀ i key : ℕ, key ∈ (packedJoinTable width (n+1))[i]! ↔ key ∈ previous[i]!)
    (residues : ℕ → List (List ℕ))
    (hres : ∀ bucket < modulus, packedRectanglesResidue chunks n width modulus bucket = residues bucket) :
    packedJoinCount (n+2) width =
      ∑ bucket ∈ Finset.range modulus, (sortedRectangleUnion (residues bucket)).length := by
  rw [packedJoinCount_eq_sortedRectangleBuckets chunks width n modulus hm previous hprevious
    hrows (packedRectangles chunks n width) rfl]
  apply Finset.sum_congr rfl
  intro bucket hbucket
  rw [← hres bucket (Finset.mem_range.mp hbucket), packedRectanglesResidue_eq, sortedRectangleBucket]

/-- Decode or generate a rectangle once, then partition its output keys. -/
def splitKeyResidues (modulus : ℕ) (keys : List ℕ) : List (List ℕ) :=
  (List.range modulus).map fun bucket => keys.filter fun key => key % modulus == bucket

theorem splitKeyResidues_entry (modulus bucket : ℕ) (hb : bucket < modulus) (keys : List ℕ) :
    (splitKeyResidues modulus keys)[bucket]! = keys.filter (fun key => key % modulus == bucket) := by
  have hi : bucket < (splitKeyResidues modulus keys).length := by
    simpa [splitKeyResidues] using hb
  simp only [getElem!_def, getElem?_pos (splitKeyResidues modulus keys) bucket hi]
  simp [splitKeyResidues]

/-- Selecting one column of verified partitions gives precisely that residue's runs. -/
theorem packedRectanglesResidue_of_splits (chunks : Array (List (List ℕ)))
    (width n modulus bucket : ℕ) (hb : bucket < modulus) (parts : List (List (List ℕ)))
    (hparts : (packedRectangles chunks n width).map (splitKeyResidues modulus) = parts) :
    packedRectanglesResidue chunks n width modulus bucket = parts.map (fun runs => runs[bucket]!) := by
  rw [packedRectanglesResidue_eq, ← hparts, List.map_map]
  simp only [Function.comp_def, splitKeyResidues_entry modulus bucket hb]

end A394819

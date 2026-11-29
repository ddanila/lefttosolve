import FaroBatches

namespace A394819

open scoped BigOperators

/-- Each record contains the shared prefix length (offset by 33),
followed by pairs of base-eight labels packed into printable characters. -/
def decodeFaroChunk (width : ℕ) (encoded : String) : List (List ℕ) :=
  let records := List.splitOnPTR (· == '|') encoded.toList
  let (_, reversed) := records.foldl (fun (previous, words) record =>
    match record with
    | [] => (previous, words)
    | first :: suffix =>
      let labels := suffix.flatMap (fun c =>
        let pair := c.toNat - 33
        [pair / 8, pair % 8])
      let word := (previous.take (first.toNat - 33) ++ labels).take width
      (word, word :: words)) (([] : List ℕ), ([] : List (List ℕ)))
  reversed.reverse

/-- Each group joins one pair of input chunks at one split. -/
def chunkedCandidateGroups (rows : Array (List (List (List ℕ)))) (n : ℕ) :
    List (List (List ℕ)) :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    rows[i]!.flatMap fun leftChunk =>
      rows[j]!.map fun rightChunk =>
        leftChunk.flatMap fun left =>
          rightChunk.flatMap fun right => joinPatterns i j left right

theorem mem_chunkedCandidates (rows : Array (List (List (List ℕ)))) (n : ℕ)
    (word : List ℕ) :
    word ∈ (chunkedCandidateGroups rows n).flatten ↔
      word ∈ tableCandidates (rows.map List.flatten) n := by
  have hrow (k : ℕ) : (rows.map List.flatten)[k]! = rows[k]!.flatten := by
    simp only [getElem!_def, Array.getElem?_map]
    cases rows[k]? <;> rfl
  simp only [chunkedCandidateGroups, tableCandidates, List.mem_flatten, List.mem_flatMap,
    List.mem_map, List.mem_range, hrow]
  constructor
  · rintro ⟨_, ⟨k, hk, leftChunk, hl, rightChunk, hr, rfl⟩, hgroup⟩
    simp only [List.mem_flatMap] at hgroup
    obtain ⟨left, hleft, right, hright, hm⟩ := hgroup
    exact ⟨k, hk, left, ⟨leftChunk, hl, hleft⟩, right, ⟨rightChunk, hr, hright⟩, hm⟩
  · rintro ⟨k, hk, left, ⟨leftChunk, hl, hleft⟩, right, ⟨rightChunk, hr, hright⟩, hm⟩
    refine ⟨_, ⟨k, hk, leftChunk, hl, rightChunk, hr, rfl⟩, ?_⟩
    simp only [List.mem_flatMap]
    exact ⟨left, hleft, right, hright, hm⟩

def groupBucket (modulus bucket : ℕ) (candidates : List (List ℕ)) : List (List ℕ) :=
  distinctPatterns (candidates.filter fun word => wordBucket modulus word == bucket)

def chunkedBucketCount (rows : Array (List (List (List ℕ))))
    (n modulus bucket : ℕ) : ℕ :=
  (distinctPatterns ((chunkedCandidateGroups rows n).flatMap (groupBucket modulus bucket))).length

theorem chunkedBucketCount_eq (rows : Array (List (List (List ℕ)))) (n modulus bucket : ℕ) :
    chunkedBucketCount rows n modulus bucket =
      (streamedBatch (rows.map List.flatten) n modulus bucket).toList.length := by
  unfold chunkedBucketCount
  have hstream (previous : Array (List (List ℕ))) :
      (streamedBatch previous n modulus bucket).toList =
        distinctPatterns ((tableCandidates previous n).filter fun word =>
          wordBucket modulus word == bucket) := by
    simp only [streamedBatch, distinctPatterns, List.foldl_filter, tableCandidates, List.foldl_flatMap]
  rw [hstream]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (distinctPatterns_nodup _)
    (distinctPatterns_nodup _)).mpr
  intro word
  simp only [mem_distinctPatterns, List.mem_filter, List.mem_flatMap, groupBucket,
    ← mem_chunkedCandidates, List.mem_flatten]
  aesop

theorem patternCount_eq_sum_chunked (width n modulus : ℕ) (hm : 0 < modulus)
    (rows : Array (List (List (List ℕ))))
    (hrows : patternTable width (n+1) = rows.map List.flatten) :
    patternCount (n+2) width =
      ∑ b ∈ Finset.range modulus, chunkedBucketCount rows n modulus b := by
  simpa only [chunkedBucketCount_eq] using
    patternCount_eq_sum_checkpoint width n modulus hm (rows.map List.flatten) hrows

end A394819

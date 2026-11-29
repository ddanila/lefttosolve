import FaroTable

namespace A394819

open scoped BigOperators

def tableCandidates (previous : Array (List (List ℕ))) (n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k =>
    previous[k+1]!.flatMap fun left =>
      previous[n+2-(k+1)]!.flatMap fun right =>
        joinPatterns (k+1) (n+2-(k+1)) left right

def finalCandidates (width n : ℕ) : List (List ℕ) :=
  tableCandidates (patternTable width (n+1)) n

theorem patternTable_step (width n : ℕ) :
    patternTable width (n+2) =
      (patternTable width (n+1)).push
        (distinctPatterns (tableCandidates (patternTable width (n+1)) n)) := by
  rw [patternTable.eq_3]
  rfl

def wordBucket (modulus : ℕ) (word : List ℕ) : ℕ :=
  word.foldl (fun hash label => (hash * 31 + label) % modulus) 0

/-- Insert accepted candidates directly as each split is traversed. -/
def streamedBatch (previous : Array (List (List ℕ))) (n modulus bucket : ℕ) :
    Std.TreeSet (List ℕ) :=
  (List.range (n+1)).foldl (fun seen k =>
    let i := k+1
    let j := n+2-i
    previous[i]!.foldl (fun seen left =>
      previous[j]!.foldl (fun seen right =>
        (joinPatterns i j left right).foldl (fun (seen : Std.TreeSet (List ℕ)) word =>
          if wordBucket modulus word == bucket then seen.insert word else seen) seen) seen) seen) {}

def batchCount (width n modulus bucket : ℕ) : ℕ :=
  (streamedBatch (patternTable width (n+1)) n modulus bucket).toList.length

theorem batchCount_eq_filtered (width n modulus bucket : ℕ) :
    batchCount width n modulus bucket =
      (distinctPatterns ((finalCandidates width n).filter fun word =>
        wordBucket modulus word == bucket)).length := by
  simp only [batchCount, streamedBatch, distinctPatterns, List.foldl_filter,
    finalCandidates, tableCandidates, List.foldl_flatMap]

theorem distinctPatterns_filter_perm (words : List (List ℕ)) (p : List ℕ → Bool) :
    (distinctPatterns (words.filter p)).Perm ((distinctPatterns words).filter p) := by
  apply (List.perm_ext_iff_of_nodup (distinctPatterns_nodup _)
    ((distinctPatterns_nodup _).filter _)).mpr
  intro word
  simp only [List.mem_filter, mem_distinctPatterns]

private theorem sum_filter_lengths (words : List (List ℕ)) (f : List ℕ → ℕ)
    {modulus : ℕ} (hf : ∀ word, f word < modulus) :
    (∑ b ∈ Finset.range modulus, (words.filter fun w => f w == b).length) =
      words.length := by
  induction words with
  | nil => simp
  | cons word words ih =>
    have hterm (b : ℕ) :
        ((word :: words).filter fun w => f w == b).length =
          (if f word = b then 1 else 0) +
            (words.filter fun w => f w == b).length := by
      by_cases h : f word = b <;> simp [h, Nat.add_comm]
    simp only [hterm, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_range, hf, if_true, List.length_cons, Nat.add_comm]

theorem patternCount_eq_sum_batches (width n modulus : ℕ) (hm : 0 < modulus) :
    patternCount (n+2) width = ∑ b ∈ Finset.range modulus, batchCount width n modulus b := by
  simp only [batchCount_eq_filtered, (distinctPatterns_filter_perm _ _).length_eq]
  rw [sum_filter_lengths]
  · exact patternTable_last width n ▸ rfl
  · intro word
    cases word using List.reverseRecOn with
    | nil => exact hm
    | append_singleton xs label =>
      simp only [wordBucket, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ hm

/-- A checkpoint can supply an already certified prefix of the pattern table. -/
theorem patternCount_eq_sum_checkpoint (width n modulus : ℕ) (hm : 0 < modulus)
    (previous : Array (List (List ℕ))) (hprevious : patternTable width (n+1) = previous) :
    patternCount (n+2) width =
      ∑ b ∈ Finset.range modulus, (streamedBatch previous n modulus b).toList.length := by
  rw [patternCount_eq_sum_batches width n modulus hm]
  simp only [batchCount, hprevious]

end A394819

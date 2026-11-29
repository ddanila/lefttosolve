import FaroTable

namespace A394819

open scoped BigOperators

def finalCandidates (width n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k =>
    (patternTable width (n+1))[k+1]!.flatMap fun left =>
      (patternTable width (n+1))[n+2-(k+1)]!.flatMap fun right =>
        joinPatterns (k+1) (n+2-(k+1)) left right

def wordBucket (modulus : ℕ) (word : List ℕ) : ℕ :=
  word.foldl (fun hash label => (hash * 31 + label) % modulus) 0

def batchCount (width n modulus bucket : ℕ) : ℕ :=
  (distinctPatterns ((finalCandidates width n).filter fun word =>
    wordBucket modulus word == bucket)).length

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
  simp only [batchCount, (distinctPatterns_filter_perm _ _).length_eq]
  rw [sum_filter_lengths]
  · exact patternTable_last width n ▸ rfl
  · intro word
    cases word using List.reverseRecOn with
    | nil => exact hm
    | append_singleton xs label =>
      simp only [wordBucket, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ hm

end A394819

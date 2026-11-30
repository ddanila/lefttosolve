import FaroPackedTableProof
import FaroBatches

namespace A394819

open scoped BigOperators

/-- Insert a block of candidates, keeping only the chosen residue class. -/
def insertPackedBatch (width i j modulus bucket : ℕ) (left right : List ℕ)
    (seen : Std.TreeSet ℕ) : Std.TreeSet ℕ :=
  left.foldl (fun keys l =>
    right.foldl (fun keys r =>
      (packedJoin width i j l r).foldl (fun (acc : Std.TreeSet ℕ) key =>
        if key % modulus == bucket then acc.insert key else acc) keys) keys) seen

theorem insertPackedBatch_append_left (width i j modulus bucket : ℕ)
    (left more right : List ℕ) (seen : Std.TreeSet ℕ) :
    insertPackedBatch width i j modulus bucket (left ++ more) right seen =
      insertPackedBatch width i j modulus bucket more right
        (insertPackedBatch width i j modulus bucket left right seen) := by
  simp only [insertPackedBatch, List.foldl_append]

theorem mem_insertPackedBatch (width i j modulus bucket : ℕ) (left right : List ℕ)
    (seen : Std.TreeSet ℕ) (key : ℕ) :
    key ∈ insertPackedBatch width i j modulus bucket left right seen ↔
      key ∈ seen ∨
        ∃ l ∈ left, ∃ r ∈ right, key ∈ packedJoin width i j l r ∧ key % modulus = bucket := by
  let step (acc : Std.TreeSet ℕ) (k : ℕ) :=
    if k % modulus == bucket then acc.insert k else acc
  have hfold (keys : List ℕ) (acc : Std.TreeSet ℕ) :
      key ∈ keys.foldl step acc ↔ key ∈ acc ∨ key ∈ keys ∧ key % modulus = bucket := by
    induction keys generalizing acc with
    | nil => simp
    | cons k rest ih =>
      rw [List.foldl_cons, ih]
      by_cases hk : k % modulus = bucket
      · simp only [step, beq_iff_eq, if_pos hk, Std.TreeSet.mem_insert, List.mem_cons]
        aesop
      · simp only [step, beq_iff_eq, if_neg hk, List.mem_cons]
        aesop
  let keys := left.flatMap fun l => right.flatMap fun r => packedJoin width i j l r
  have he : insertPackedBatch width i j modulus bucket left right seen = keys.foldl step seen := by
    simp only [insertPackedBatch, keys, step, List.foldl_flatMap]
  rw [he, hfold]
  simp only [keys, List.mem_flatMap]
  aesop

def packedBatchSet (previous : Array (List ℕ)) (width n modulus bucket : ℕ) : Std.TreeSet ℕ :=
  (List.range (n+1)).foldl (fun seen k =>
    let i := k+1
    let j := n+2-i
    insertPackedBatch width i j modulus bucket previous[i]! previous[j]! seen) {}

def packedBatchSize (previous : Array (List ℕ)) (width n modulus bucket : ℕ) : ℕ :=
  (packedBatchSet previous width n modulus bucket).size

private theorem packedBatchSet_eq_collect (previous : Array (List ℕ))
    (width n modulus bucket : ℕ) :
    packedBatchSet previous width n modulus bucket =
      collectKeys ((packedCandidates previous n width).filter (fun key => key % modulus == bucket)) := by
  simp only [packedBatchSet, insertPackedBatch, collectKeys, packedCandidates,
    List.foldl_filter, List.foldl_flatMap]

private theorem collectKeys_filter_perm (keys : List ℕ) (p : ℕ → Bool) :
    (collectKeys (keys.filter p)).toList.Perm ((collectKeys keys).toList.filter p) := by
  have hnodup (ks : List ℕ) : (collectKeys ks).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))
  apply (List.perm_ext_iff_of_nodup (hnodup _) ((hnodup _).filter _)).mpr
  intro key
  simp only [mem_collectKeys, List.mem_filter]

theorem packedBatchSize_eq_of_row_membership {prev other : Array (List ℕ)}
    (width n modulus bucket : ℕ)
    (hrows : ∀ i key : ℕ, key ∈ prev[i]! ↔ key ∈ other[i]!) :
    packedBatchSize prev width n modulus bucket =
      packedBatchSize other width n modulus bucket := by
  simp only [packedBatchSize, packedBatchSet_eq_collect, ← Std.TreeSet.length_toList]
  have hnodup (keys : List ℕ) : (collectKeys keys).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (hnodup _) (hnodup _)).mpr
  intro key
  simp only [mem_collectKeys, List.mem_filter, packedCandidates, List.mem_flatMap]
  constructor
  · rintro ⟨⟨k, hk, l, hl, r, hr, he⟩, hb⟩
    exact ⟨⟨k, hk, l, (hrows _ _).mp hl, r, (hrows _ _).mp hr, he⟩, hb⟩
  · rintro ⟨⟨k, hk, l, hl, r, hr, he⟩, hb⟩
    exact ⟨⟨k, hk, l, (hrows _ _).mpr hl, r, (hrows _ _).mpr hr, he⟩, hb⟩

/-- Count the final row in disjoint residue classes using a certified checkpoint. -/
theorem packedJoinCount_eq_sum_batches (width n modulus : ℕ) (hm : 0 < modulus)
    (previous : Array (List ℕ)) (hprevious : packedJoinTable width (n+1) = previous) :
    packedJoinCount (n+2) width =
      ∑ bucket ∈ Finset.range modulus, packedBatchSize previous width n modulus bucket := by
  have hlast := packedJoinTable_last width n
  rw [hprevious] at hlast
  unfold packedJoinCount
  rw [hlast]
  simp only [packedBatchSize, packedBatchSet_eq_collect, ← Std.TreeSet.length_toList,
    (collectKeys_filter_perm _ _).length_eq]
  exact (sum_filter_lengths _ (fun key => key % modulus) (fun _ => Nat.mod_lt _ hm)).symm

/-- Checkpoint rows may be stored in any order, provided their membership is certified. -/
theorem packedJoinCount_eq_sum_batches_of_rows (width n modulus : ℕ) (hm : 0 < modulus)
    (previous : Array (List ℕ))
    (hrows : ∀ i key : ℕ, key ∈ (packedJoinTable width (n+1))[i]! ↔ key ∈ previous[i]!) :
    packedJoinCount (n+2) width =
      ∑ bucket ∈ Finset.range modulus, packedBatchSize previous width n modulus bucket := by
  rw [packedJoinCount_eq_sum_batches width n modulus hm _ rfl]
  apply Finset.sum_congr rfl
  intro bucket _
  exact packedBatchSize_eq_of_row_membership width n modulus bucket hrows

end A394819

import FaroPackedCheckpoint

namespace A394819

/-- The sorted keys contributed by one rectangle of child chunks. -/
def packedRectangle (width i j : ℕ) (left right : List ℕ) : List ℕ :=
  (insertPackedBatch width i j 1 0 left right {}).toList

theorem mem_packedRectangle (width i j : ℕ) (left right : List ℕ) (key : ℕ) :
    key ∈ packedRectangle width i j left right ↔
      ∃ l ∈ left, ∃ r ∈ right, key ∈ packedJoin width i j l r := by
  rw [packedRectangle, Std.TreeSet.mem_toList, mem_insertPackedBatch]
  simp [Nat.mod_one]

/-- Generate the keys for a row from independently evaluated rectangles. -/
def packedRectangles (chunks : Array (List (List ℕ))) (n width : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    chunks[i]!.flatMap fun left =>
      chunks[j]!.map fun right => packedRectangle width i j left right

theorem mem_packedRectangles (chunks : Array (List (List ℕ))) (n width key : ℕ)
    (previous : Array (List ℕ)) (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!) :
    key ∈ (packedRectangles chunks n width).flatten ↔ key ∈ packedCandidates previous n width := by
  simp only [packedRectangles, packedCandidates, List.mem_flatten, List.mem_flatMap,
    List.mem_map, ← hprevious]
  constructor
  · rintro ⟨rectangle, ⟨k, hk, lb, hlb, rb, hrb, rfl⟩, hkey⟩
    obtain ⟨left, hl, right, hr, hj⟩ := (mem_packedRectangle _ _ _ _ _ _).mp hkey
    exact ⟨k, hk, left, ⟨lb,hlb,hl⟩, right, ⟨rb,hrb,hr⟩, hj⟩
  · rintro ⟨k,hk,left,⟨lb,hlb,hl⟩,right,⟨rb,hrb,hr⟩,hj⟩
    exact ⟨_, ⟨k,hk,lb,hlb,rb,hrb,rfl⟩,
      (mem_packedRectangle _ _ _ _ _ _).mpr ⟨left,hl,right,hr,hj⟩⟩

/-- A rectangle check can use a different partition of the certified prefix rows. -/
theorem packedCandidates_mem_congr {width n : ℕ} (rows other : Array (List ℕ))
    (hrows : ∀ i, 0 < i → i ≤ n+1 → ∀ key, key ∈ rows[i]! ↔ key ∈ other[i]!)
    (key : ℕ) :
    key ∈ packedCandidates rows n width ↔ key ∈ packedCandidates other n width := by
  simp only [packedCandidates, List.mem_flatMap, List.mem_range]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  have hi : 0 < k+1 := by omega
  have hib : k+1 ≤ n+1 := by omega
  have hj : 0 < n+2-(k+1) := by omega
  have hjb : n+2-(k+1) ≤ n+1 := by omega
  simp only [hrows _ hi hib, hrows _ hj hjb]

/-- Certify the next row from the union of the checked rectangles. -/
theorem checkpointRow_of_rectangles (chunks : Array (List (List ℕ))) (n width : ℕ)
    (previous : Array (List ℕ)) (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles)
    (row : List ℕ) (hrow : (collectKeys rectangles.flatten).toList = row) :
    ∀ key : ℕ, key ∈ packedCandidates previous n width ↔ key ∈ row := by
  intro key
  rw [← hrow, mem_collectKeys, ← hrect]
  exact (mem_packedRectangles chunks n width key previous hprevious).symm

/-- Check the union of the rectangle outputs in independent residue buckets. -/
theorem checkpointRow_of_rectangle_buckets (chunks : Array (List (List ℕ))) (n width : ℕ)
    (previous : Array (List ℕ)) (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles)
    (row : List ℕ) (modulus : ℕ) (hm : 0 < modulus)
    (hcheck : ∀ b < modulus,
      checkpointBucket rectangles.flatten modulus b = checkpointBucket row modulus b) :
    ∀ key : ℕ, key ∈ packedCandidates previous n width ↔ key ∈ row := by
  intro key
  have h := hcheck (key % modulus) (Nat.mod_lt _ hm)
  have he := Iff.of_eq (congrArg (fun xs : List ℕ => key ∈ xs) h)
  simp only [checkpointBucket, mem_collectKeys, List.mem_filter, beq_self_eq_true, and_true] at he
  rw [← he, ← hrect]
  exact (mem_packedRectangles chunks n width key previous hprevious).symm

theorem packedBatchSize_eq_rectangleBucket (chunks : Array (List (List ℕ)))
    (width n modulus bucket : ℕ) (previous : Array (List ℕ))
    (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles) :
    packedBatchSize previous width n modulus bucket =
      (checkpointBucket rectangles.flatten modulus bucket).length := by
  simp only [packedBatchSize, packedBatchSet_eq_collect, ← Std.TreeSet.length_toList,
    checkpointBucket, ← hrect]
  have hnodup (keys : List ℕ) : (collectKeys keys).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (hnodup _) (hnodup _)).mpr
  intro key
  simp only [mem_collectKeys, List.mem_filter,
    mem_packedRectangles chunks n width key previous hprevious]

theorem packedJoinCount_eq_rectangleBuckets (chunks : Array (List (List ℕ)))
    (width n modulus : ℕ) (hm : 0 < modulus) (previous : Array (List ℕ))
    (hprevious : ∀ i : ℕ, (chunks[i]!).flatten = previous[i]!)
    (hrows : ∀ i key : ℕ, key ∈ (packedJoinTable width (n+1))[i]! ↔ key ∈ previous[i]!)
    (rectangles : List (List ℕ)) (hrect : packedRectangles chunks n width = rectangles) :
    packedJoinCount (n+2) width =
      ∑ bucket ∈ Finset.range modulus, (checkpointBucket rectangles.flatten modulus bucket).length := by
  rw [packedJoinCount_eq_sum_batches_of_rows width n modulus hm previous hrows]
  apply Finset.sum_congr rfl
  intro bucket _
  exact packedBatchSize_eq_rectangleBucket chunks width n modulus bucket previous hprevious
    rectangles hrect

end A394819

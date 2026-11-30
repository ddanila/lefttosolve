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

end A394819

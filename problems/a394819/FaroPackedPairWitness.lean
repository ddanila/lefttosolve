import FaroPackedPairCoverage

namespace A394819

/-- A slot witness selects one proposed entry in the candidate's own bucket. -/
def indexedPairCover (modulus : ℕ) (buckets : Array (List PackedPair)) :
    List PackedPair → List ℕ → Bool
  | [], [] => true
  | key :: keys, slot :: slots =>
    ((buckets[key.2 % modulus]!)[slot]? == some key) && indexedPairCover modulus buckets keys slots
  | _, _ => false

theorem mem_of_indexedPairCover (modulus : ℕ) (buckets : Array (List PackedPair))
    (keys : List PackedPair) (slots : List ℕ) (h : indexedPairCover modulus buckets keys slots = true)
    (key : PackedPair) (hm : key ∈ keys) : key ∈ buckets[key.2 % modulus]! := by
  induction keys generalizing slots with
  | nil => simp at hm
  | cons first rest ih =>
    cases slots with
    | nil => simp [indexedPairCover] at h
    | cons slot slots =>
      simp only [indexedPairCover, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact List.mem_of_getElem? h.1
      · exact ih slots h.2 ht

/-- Witnesses can also check one rectangle of the split's child rows. -/
theorem pairChunkCovered_of_slots (width width' i j modulus : ℕ)
    (lefts rights : List PackedPair) (buckets : Array (List PackedPair)) (slots : List ℕ)
    (h : indexedPairCover modulus buckets
      (lefts.flatMap fun left => rights.flatMap fun right => packedPairJoin width width' i j left right)
      slots = true) :
    pairChunkCovered width width' i j modulus lefts rights buckets = true := by
  apply (pairChunkCovered_spec width width' i j modulus lefts rights buckets).mpr
  intro left hl right hr key hm
  apply mem_of_indexedPairCover _ _ _ _ h key
  exact List.mem_flatMap.mpr ⟨left, hl, List.mem_flatMap.mpr ⟨right, hr, hm⟩⟩

/-- Use the same candidate order as the corresponding product of child rows. -/
def pairSplitCandidates (width width' i j : ℕ) (chunks : Array (List (List PackedPair))) :
    List PackedPair :=
  (chunks[i]!).flatten.flatMap fun left =>
    (chunks[j]!).flatten.flatMap fun right => packedPairJoin width width' i j left right

theorem pairSplitCovered_of_slots (width width' i j modulus : ℕ)
    (chunks : Array (List (List PackedPair))) (buckets : Array (List PackedPair)) (slots : List ℕ)
    (h : indexedPairCover modulus buckets (pairSplitCandidates width width' i j chunks) slots = true) :
    pairSplitCovered width width' i j modulus chunks buckets = true := by
  simp only [pairSplitCovered, List.all_eq_true]
  intro lefts hls rights hrs
  apply (pairChunkCovered_spec width width' i j modulus lefts rights buckets).mpr
  intro left hl right hr key hm
  apply mem_of_indexedPairCover _ _ _ _ h key
  simp only [pairSplitCandidates, List.mem_flatMap, List.mem_flatten]
  exact ⟨left, ⟨lefts, hls, hl⟩, right, ⟨rights, hrs, hr⟩, hm⟩

/-- Decode little-endian slot indices using the radix selected by the generator. -/
def decodePairSlots (radix : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, payload => payload % radix :: decodePairSlots radix n (payload / radix)

end A394819

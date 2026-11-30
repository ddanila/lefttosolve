import FaroPackedBatches

namespace A394819

private def decodeKeySuffix : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, payload, _ => (0, payload)
  | count+1, payload, old =>
    let literal := payload % 2 == 1
    let label := if literal then (payload / 2) % 8 else old % 16
    let next := if literal then payload / 16 else payload / 2
    let (tail, remainder) := decodeKeySuffix count next (old / 16)
    (label + 16*tail, remainder)

/-- Decode the prefix and predicted suffix directly into a packed base-16 key. -/
private def readKeyRows (length : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count+1, payload, previous =>
    let shared := payload % 64
    let base := 16^shared
    let (suffix, remainder) := decodeKeySuffix (length-shared) (payload/64) (previous/base)
    let key := previous % base + base*suffix
    key :: readKeyRows length count remainder key

def decodePackedKeyChunk (length count payload : ℕ) : List ℕ :=
  readKeyRows length count payload 0

/-- The expected key list in one bucket of a proposed row. -/
def checkpointBucket (row : List ℕ) (modulus bucket : ℕ) : List ℕ :=
  (collectKeys (row.filter fun key => key % modulus == bucket)).toList

/-- Bucket equality verifies membership of the entire proposed row. -/
theorem checkpointRow_of_buckets (previous : Array (List ℕ)) (row : List ℕ)
    (width n modulus : ℕ) (hm : 0 < modulus)
    (hcheck : ∀ b < modulus,
      (packedBatchSet previous width n modulus b).toList = checkpointBucket row modulus b)
    (key : ℕ) :
    key ∈ packedCandidates previous n width ↔ key ∈ row := by
  have he := hcheck (key % modulus) (Nat.mod_lt _ hm)
  rw [packedBatchSet_eq_collect, checkpointBucket] at he
  have hmem := Iff.of_eq (congrArg (fun xs : List ℕ => key ∈ xs) he)
  simpa only [mem_collectKeys, List.mem_filter, beq_self_eq_true, and_true] using hmem

/-- Validate a packed checkpoint from its base rows and independent row checks. -/
theorem packedCheckpoint_valid (width bound : ℕ) (rows : Array (List ℕ))
    (hsize : rows.size = bound+1) (h0 : rows[0]! = [])
    (h1 : 0 < bound → rows[1]! = [0])
    (hstep : ∀ k, k+2 ≤ bound → ∀ key : ℕ,
      key ∈ packedCandidates rows k width ↔ key ∈ rows[k+2]!) :
    ∀ i key : ℕ, key ∈ (packedJoinTable width bound)[i]! ↔ key ∈ rows[i]! := by
  have hrow (i : ℕ) (hi : i ≤ bound) (key : ℕ) :
      key ∈ (packedJoinTable width i)[i]! ↔ key ∈ rows[i]! := by
    induction i using Nat.strong_induction_on generalizing key with
    | h i ih =>
      cases i with
      | zero =>
        change key ∈ [] ↔ _
        rw [h0]
      | succ i =>
        cases i with
        | zero =>
          change key ∈ [0] ↔ _
          rw [h1 (by omega)]
        | succ i =>
          change key ∈ (packedJoinTable width (i+2))[i+2]! ↔ _
          rw [packedJoinTable_last, mem_collectKeys, ← hstep i hi]
          simp only [packedCandidates, List.mem_flatMap, List.mem_range]
          constructor
          · rintro ⟨k, hk, left, hl, right, hr, hm⟩
            rw [packedJoinTable_entry width (i+1) (k+1) (by omega)] at hl
            rw [packedJoinTable_entry width (i+1) (i+2-(k+1)) (by omega)] at hr
            exact ⟨k, hk, left, (ih (k+1) (by omega) (by omega) left).mp hl,
              right, (ih (i+2-(k+1)) (by omega) (by omega) right).mp hr, hm⟩
          · rintro ⟨k, hk, left, hl, right, hr, hm⟩
            refine ⟨k, hk, left, ?_, right, ?_, hm⟩
            · rw [packedJoinTable_entry width (i+1) (k+1) (by omega)]
              exact (ih (k+1) (by omega) (by omega) left).mpr hl
            · rw [packedJoinTable_entry width (i+1) (i+2-(k+1)) (by omega)]
              exact (ih (i+2-(k+1)) (by omega) (by omega) right).mpr hr
  intro i key
  by_cases hi : i ≤ bound
  · rw [packedJoinTable_entry width bound i hi]
    exact hrow i hi key
  · have hlt₁ : ¬ i < (packedJoinTable width bound).size := by
      rw [packedJoinTable_size]
      omega
    have hlt₂ : ¬ i < rows.size := by rw [hsize]; omega
    rw [getElem!_neg (packedJoinTable width bound) i hlt₁, getElem!_neg rows i hlt₂]

/-- Certify one more checkpoint row using an already verified prefix. -/
theorem packedCheckpoint_extend (width n : ℕ) (rows : Array (List ℕ)) (next : List ℕ)
    (hsize : rows.size = n+2)
    (hrows : ∀ i key : ℕ, key ∈ (packedJoinTable width (n+1))[i]! ↔ key ∈ rows[i]!)
    (hnext : ∀ key : ℕ, key ∈ packedCandidates rows n width ↔ key ∈ next) :
    ∀ i key : ℕ, key ∈ (packedJoinTable width (n+2))[i]! ↔ key ∈ (rows.push next)[i]! := by
  intro i key
  rcases lt_trichotomy i (n+2) with hi | rfl | hi
  · rw [packedJoinTable_entry width (n+2) i (by omega),
      ← packedJoinTable_entry width (n+1) i (by omega), hrows]
    have hlt : i < rows.size := by omega
    simp only [getElem!_def, Array.getElem?_push_lt hlt, getElem?_pos rows i hlt]
  · have he : (rows.push next)[n+2]! = next := by
      simp only [getElem!_def, Array.getElem?_push, hsize, if_true]
    rw [packedJoinTable_last, mem_collectKeys, he, ← hnext]
    simp only [packedCandidates, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, left, hl, right, hr, hm⟩
      exact ⟨k, hk, left, (hrows _ _).mp hl, right, (hrows _ _).mp hr, hm⟩
    · rintro ⟨k, hk, left, hl, right, hr, hm⟩
      exact ⟨k, hk, left, (hrows _ _).mpr hl, right, (hrows _ _).mpr hr, hm⟩
  · have hlt₁ : ¬ i < (packedJoinTable width (n+2)).size := by
      rw [packedJoinTable_size]
      omega
    have hlt₂ : ¬ i < (rows.push next).size := by rw [Array.size_push, hsize]; omega
    rw [getElem!_neg _ i hlt₁, getElem!_neg _ i hlt₂]

theorem packedJoinCount_eq_checkpoint_length {width blocks : ℕ} (rows : Array (List ℕ))
    (hrows : ∀ key : ℕ, key ∈ (packedJoinTable width blocks)[blocks]! ↔ key ∈ rows[blocks]!)
    (hnd : (rows[blocks]!).Nodup) :
    packedJoinCount blocks width = (rows[blocks]!).length :=
  ((List.perm_ext_iff_of_nodup (packedJoinTable_nodup width blocks) hnd).mpr hrows).length_eq

end A394819

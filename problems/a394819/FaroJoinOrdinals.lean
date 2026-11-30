import FaroPackedJoin

namespace A394819

def packedJoinStride (leftSize rightSize : Nat) : Nat :=
  if leftSize ∣ rightSize ∨ rightSize ∣ leftSize then 2 else 1

theorem packedJoin_length_eq_stride (width leftSize rightSize left right : Nat) :
    (packedJoin width leftSize rightSize left right).length =
      packedJoinStride leftSize rightSize := by
  by_cases allowed : leftSize ∣ rightSize ∨ rightSize ∣ leftSize <;>
    simp [packedJoin, packedJoinStride, allowed]

/-- Decode the row-major pair index and the operation within that pair. -/
def packedJoinAtSplitOrdinal (width leftSize rightSize : Nat)
    (left right : Array Nat) (rank : Nat) : Nat :=
  let stride := packedJoinStride leftSize rightSize
  let pair := rank / stride
  (packedJoin width leftSize rightSize left[pair / right.size]! right[pair % right.size]!)[rank % stride]!

theorem packedJoinAtSplitOrdinal_encode (width leftSize rightSize : Nat)
    (left right : Array Nat) (i j op : Nat) (hj : j < right.size)
    (hop : op < packedJoinStride leftSize rightSize) :
    packedJoinAtSplitOrdinal width leftSize rightSize left right
      (packedJoinStride leftSize rightSize * (right.size * i + j) + op) =
      (packedJoin width leftSize rightSize left[i]! right[j]!)[op]! := by
  have stridePos : 0 < packedJoinStride leftSize rightSize := by omega
  have rightPos : 0 < right.size := by omega
  simp only [packedJoinAtSplitOrdinal, Nat.mul_add_div stridePos,
    Nat.div_eq_of_lt hop, Nat.add_zero, Nat.mul_add_div rightPos, Nat.div_eq_of_lt hj,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hop, Nat.mod_eq_of_lt hj]

/-- Evaluate an ordinal in the concatenation-then-shuffle order for each pair
of child keys, with the left size increasing from one to `blocks - 1`. -/
def packedJoinAtOrdinal (width blocks : Nat) (rows : Array (Array Nat)) (ordinal : Nat) :
    Nat :=
  let rec findSplit (leftSize : Nat) : Nat → Nat → Nat
    | 0, _ => 0
    | remaining + 1, rank =>
      let rightSize := blocks - leftSize
      let left := rows[leftSize]!
      let right := rows[rightSize]!
      let stride := packedJoinStride leftSize rightSize
      let count := left.size * right.size * stride
      if rank < count then
        packedJoinAtSplitOrdinal width leftSize rightSize left right rank
      else
        findSplit (leftSize + 1) remaining (rank - count)
  findSplit 1 (blocks - 1) ordinal

/-- Decode the least significant ordinal first, using a fixed number of bits
per entry. Child keys must use the same row order as the encoder. -/
def decodeJoinOrdinals (width blocks bits count payload : Nat)
    (rows : Array (Array Nat)) : List Nat :=
  let rec decode : Nat → Nat → List Nat
    | 0, _ => []
    | remaining + 1, rest =>
      packedJoinAtOrdinal width blocks rows (rest % (2^bits)) ::
        decode remaining (rest >>> bits)
  decode count payload

/-- Match each generated key to a supplied row position. Checks can be divided
into chunks because each key has its own witness. -/
def checkJoinCoverage (row : Array Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | key :: keys, index :: indices =>
    (row[index]? == some key) && checkJoinCoverage row keys indices
  | _, _ => false

theorem checkJoinCoverage_subset (row : Array Nat) (keys indices : List Nat)
    (checked : checkJoinCoverage row keys indices = true) : keys ⊆ row.toList := by
  induction keys generalizing indices with
  | nil => simp
  | cons key keys ih =>
    cases indices with
    | nil => simp [checkJoinCoverage] at checked
    | cons index indices =>
      simp only [checkJoinCoverage, Bool.and_eq_true, beq_iff_eq] at checked
      intro entry member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · by_cases valid : index < row.size
        · rw [getElem?_pos row index valid, Option.some.injEq] at checked
          exact checked.1 ▸ Array.getElem_mem_toList valid
        · simp [getElem?_neg row index valid] at checked
      · exact ih indices checked.2 member

/-- Verify that the two ordinals in each pair yield the same key. -/
def checkDuplicateJoinOrdinals (join : Nat → Nat) (duplicates : List (Nat × Nat)) : Bool :=
  duplicates.all fun (ordinal, representative) => join ordinal == join representative

theorem duplicateJoinOrdinal_eq (join : Nat → Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    {ordinal representative : Nat} (member : (ordinal, representative) ∈ duplicates) :
    join ordinal = join representative :=
  beq_iff_eq.mp (List.all_eq_true.mp checked (ordinal, representative) member)

/-- A checked duplicate inherits membership from the chosen representative. -/
theorem duplicateJoinOrdinal_mem (join : Nat → Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    {ordinal representative : Nat} (member : (ordinal, representative) ∈ duplicates)
    {row : List Nat} (covered : join representative ∈ row) : join ordinal ∈ row :=
  duplicateJoinOrdinal_eq join duplicates checked member ▸ covered

/-- A row of representative keys covers a range of joins if every ordinal is
a representative or a checked duplicate whose target is a representative. -/
theorem joinOrdinalRange_subset (join : Nat → Nat) (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    (partition : List.range count ⊆ representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    (List.range count).map join ⊆ representatives.map join := by
  intro key member
  obtain ⟨ordinal, inRange, rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp (partition inRange) with chosen | duplicate
  · exact List.mem_map_of_mem chosen
  · obtain ⟨⟨source, target⟩, pair, same⟩ := List.mem_map.mp duplicate
    change source = ordinal at same
    subst source
    exact duplicateJoinOrdinal_mem join duplicates checked pair
      (List.mem_map_of_mem (targets (List.mem_map_of_mem pair)))

theorem mem_joinOrdinalRange_iff (join : Nat → Nat) (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    (partition : List.range count ⊆ representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives)
    (bounded : representatives ⊆ List.range count) (key : Nat) :
    key ∈ (List.range count).map join ↔ key ∈ representatives.map join := by
  refine ⟨fun member => joinOrdinalRange_subset join count representatives duplicates checked partition targets member, ?_⟩
  intro member
  obtain ⟨ordinal, selected, rfl⟩ := List.mem_map.mp member
  exact List.mem_map_of_mem (bounded selected)

/-- Set exactly the bits indexed by the supplied ordinals. -/
def joinOrdinalMask : List Nat → Nat
  | [] => 0
  | ordinal :: rest => 2^ordinal ||| joinOrdinalMask rest

theorem testBit_joinOrdinalMask (ordinals : List Nat) (ordinal : Nat) :
    (joinOrdinalMask ordinals).testBit ordinal = true ↔ ordinal ∈ ordinals := by
  induction ordinals with
  | nil => simp [joinOrdinalMask]
  | cons head tail ih =>
    simp only [joinOrdinalMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

/-- Bitmap equality certifies the ordinal partition and checks duplicate targets. -/
theorem joinOrdinalPartition_of_masks (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (complete : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.fst)) =
      2^count - 1)
    (closed : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.snd)) =
      joinOrdinalMask representatives) :
    (List.range count ⊆ representatives ++ duplicates.map Prod.fst) ∧
    (duplicates.map Prod.snd ⊆ representatives) ∧
    (representatives ⊆ List.range count) := by
  have allOrdinals (ordinal : Nat) :
      ordinal ∈ representatives ∨ ordinal ∈ duplicates.map Prod.fst ↔ ordinal < count := by
    have bits := congrArg (fun mask => Nat.testBit mask ordinal) complete
    simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one] at bits
    rw [← testBit_joinOrdinalMask, ← testBit_joinOrdinalMask (duplicates.map Prod.fst),
      ← Bool.or_eq_true, bits, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro ordinal member
    exact List.mem_append.mpr ((allOrdinals ordinal).mpr (List.mem_range.mp member))
  · intro ordinal member
    have bits := congrArg (fun mask => Nat.testBit mask ordinal) closed
    simp only [Nat.testBit_or, (testBit_joinOrdinalMask _ _).mpr member,
      Bool.or_true] at bits
    exact (testBit_joinOrdinalMask _ _).mp bits.symm
  · intro ordinal member
    exact List.mem_range.mpr ((allOrdinals ordinal).mp (Or.inl member))

theorem checkDuplicateJoinOrdinals_of_batches (join : Nat → Nat)
    (duplicates : List (Nat × Nat)) (size : Nat) (positive : 0 < size)
    (checked : ∀ k, k * size < duplicates.length →
      checkDuplicateJoinOrdinals join ((duplicates.drop (k * size)).take size) = true) :
    checkDuplicateJoinOrdinals join duplicates = true := by
  apply List.all_eq_true.mpr
  intro pair member
  obtain ⟨index, bounded, same⟩ := List.mem_iff_getElem.mp member
  have split := Nat.mod_add_div index size
  have start : index / size * size < duplicates.length := by
    rw [Nat.mul_comm]
    omega
  have inside : index % size < ((duplicates.drop (index / size * size)).take size).length := by
    rw [List.length_take, List.length_drop, Nat.lt_min, Nat.mul_comm]
    exact ⟨Nat.mod_lt _ positive, by omega⟩
  have inBatch : pair ∈ (duplicates.drop (index / size * size)).take size := by
    apply List.mem_iff_getElem.mpr
    refine ⟨index % size, inside, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have position : index / size * size + index % size = index := by
      rw [Nat.mul_comm]
      omega
    simpa only [position] using same
  exact List.all_eq_true.mp (checked _ start) pair inBatch

end A394819

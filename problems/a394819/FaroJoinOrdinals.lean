import FaroPackedTableProof

namespace A394819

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
      let stride := if leftSize ∣ rightSize ∨ rightSize ∣ leftSize then 2 else 1
      let count := left.size * right.size * stride
      if rank < count then
        let pair := rank / stride
        let l := left[pair / right.size]!
        let r := right[pair % right.size]!
        (packedJoin width leftSize rightSize l r)[rank % stride]!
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

/-- Set equality checks the structural conditions independently of join evaluation. -/
theorem joinOrdinalPartition_of_sets (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (complete : (collectKeys (representatives ++ duplicates.map Prod.fst)).toList =
      List.range count)
    (closed : (collectKeys (duplicates.map Prod.snd ++ representatives)).toList =
      (collectKeys representatives).toList) :
    (List.range count ⊆ representatives ++ duplicates.map Prod.fst) ∧
    (duplicates.map Prod.snd ⊆ representatives) ∧
    (representatives ⊆ List.range count) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ordinal member
    rw [← complete, mem_collectKeys] at member
    exact member
  · intro ordinal member
    apply (mem_collectKeys representatives ordinal).mp
    rw [← closed, mem_collectKeys]
    exact List.mem_append_left _ member
  · intro ordinal member
    rw [← complete, mem_collectKeys]
    exact List.mem_append_left _ member

end A394819

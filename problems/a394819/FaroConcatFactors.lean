import FaroJoinOrdinals

namespace A394819

/-- A weighted packed key has the block count needed to concatenate it. -/
private def combinePackedFactors (width : Nat) (left right : Nat × Nat) : Nat × Nat :=
  (left.1 + right.1, packedConcatKey width left.1 right.1 left.2 right.2)

private theorem combinePackedFactors_assoc (width : Nat) (a b c : Nat × Nat) :
    combinePackedFactors width (combinePackedFactors width a b) c =
      combinePackedFactors width a (combinePackedFactors width b c) := by
  simp only [combinePackedFactors, Nat.add_assoc, packedConcatKey_assoc]

/-- An index identifies an unevaluated factor in the corresponding child row. -/
def packedFactorValue (keyAt : Nat → Nat → Nat) (factor : Nat × Nat) : Nat × Nat :=
  (factor.1, keyAt factor.1 factor.2)

/-- Concatenate the indexed factors from left to right. -/
def packedFactorProduct (width : Nat) (keyAt : Nat → Nat → Nat)
    (factors : List (Nat × Nat)) : Nat × Nat :=
  factors.foldr (fun factor tail => combinePackedFactors width (packedFactorValue keyAt factor) tail)
    (0, 0)

theorem packedFactorProduct_singleton (width : Nat) (keyAt : Nat → Nat → Nat)
    (factor : Nat × Nat) :
    packedFactorProduct width keyAt [factor] = packedFactorValue keyAt factor := by
  simp [packedFactorProduct, combinePackedFactors, packedFactorValue, packedConcatKey]
  exact Or.inr rfl

theorem packedFactorProduct_append (width : Nat) (keyAt : Nat → Nat → Nat)
    (left right : List (Nat × Nat)) :
    packedFactorProduct width keyAt (left ++ right) =
      (let a := packedFactorProduct width keyAt left
       let b := packedFactorProduct width keyAt right
       (a.1 + b.1, packedConcatKey width a.1 b.1 a.2 b.2)) := by
  change packedFactorProduct width keyAt (left ++ right) =
    combinePackedFactors width (packedFactorProduct width keyAt left) (packedFactorProduct width keyAt right)
  induction left with
  | nil =>
    simp [packedFactorProduct, combinePackedFactors, packedConcatKey]
  | cons first tail ih =>
    simp only [List.cons_append, packedFactorProduct, List.foldr_cons] at ih ⊢
    rw [ih, combinePackedFactors_assoc]

/-- Flatten concatenation nodes while keeping shuffles as individual factors. -/
def ordinalConcatFactors (fields : Array (Nat × Nat × Nat)) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, blocks, index => [(blocks, index)]
  | fuel + 1, blocks, index =>
    let (count, bits, payload) := fields[blocks]!
    if blocks ≤ 1 || index ≥ count then [(blocks, index)]
    else
      let ordinal := (payload >>> (bits * index)) % (2^bits)
      match packedJoinAddress blocks (ordinalEncodedRowSize fields) ordinal with
      | none => [(blocks, index)]
      | some address =>
        if address.operation = 0 then
          ordinalConcatFactors fields fuel address.leftSize address.leftIndex ++
            ordinalConcatFactors fields fuel address.rightSize address.rightIndex
        else [(blocks, index)]

/-- Give each row exactly enough fuel to evaluate its key. -/
def ordinalFactorKey (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks index : Nat) : Nat :=
  ordinalEncodedKeyAt width fields blocks blocks index

theorem ordinalConcatFactors_product (width : Nat) (fields : Array (Nat × Nat × Nat))
    (fuel blocks index : Nat) :
    packedFactorProduct width (ordinalFactorKey width fields)
      (ordinalConcatFactors fields fuel blocks index) =
    (blocks, ordinalFactorKey width fields blocks index) := by
  induction fuel generalizing blocks index with
  | zero => simp [ordinalConcatFactors, packedFactorProduct_singleton, packedFactorValue]
  | succ fuel ih =>
    rw [ordinalConcatFactors]
    generalize field : fields[blocks]! = row
    rcases row with ⟨count, bits, payload⟩
    dsimp only
    split
    · simp [packedFactorProduct_singleton, packedFactorValue]
    rename_i active
    split
    · simp [packedFactorProduct_singleton, packedFactorValue]
    rename_i address found
    split
    · rename_i concat
      obtain ⟨leftPos, rightPos, sizeEq⟩ := packedJoinAddress_sizes _ _ _ _ found
      rw [packedFactorProduct_append, ih, ih]
      simp only
      have keyEq : ordinalFactorKey width fields blocks index =
          packedConcatKey width address.leftSize address.rightSize
            (ordinalFactorKey width fields address.leftSize address.leftIndex)
            (ordinalFactorKey width fields address.rightSize address.rightIndex) := by
        cases blocks with
        | zero => omega
        | succ blocks =>
          simp only [ordinalFactorKey, ordinalEncodedKeyAt, field, active]
          rw [packedJoinAtOrdinalWith_eq_address, found]
          simp only [Option.map_some, Option.getD_some]
          rw [address.eval_concat _ _ concat]
          rw [ordinalEncodedKeyAt_fuel_irrelevant width fields address.leftSize blocks
            address.leftSize (by omega) (by omega) address.leftIndex,
            ordinalEncodedKeyAt_fuel_irrelevant width fields address.rightSize blocks
              address.rightSize (by omega) (by omega) address.rightIndex]
          rfl
      rw [sizeEq, keyEq]
    · simp [packedFactorProduct_singleton, packedFactorValue]

/-- Only concatenations can use the comparison on factor indices. -/
def ordinalJoinConcatFactors (fields : Array (Nat × Nat × Nat)) (blocks ordinal : Nat) :
    Option (List (Nat × Nat)) :=
  match packedJoinAddress blocks (ordinalEncodedRowSize fields) ordinal with
  | none => none
  | some address =>
    if address.operation = 0 then
      some (ordinalConcatFactors fields blocks address.leftSize address.leftIndex ++
        ordinalConcatFactors fields blocks address.rightSize address.rightIndex)
    else none

theorem ordinalJoinConcatFactors_eval (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks ordinal : Nat) (factors : List (Nat × Nat))
    (found : ordinalJoinConcatFactors fields blocks ordinal = some factors) :
    packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt width fields (blocks-1)) ordinal =
      (packedFactorProduct width (ordinalFactorKey width fields) factors).2 := by
  simp only [ordinalJoinConcatFactors] at found
  split at found
  · contradiction
  rename_i address decoded
  split at found
  · rename_i concat
    injection found with equal
    subst factors
    obtain ⟨leftPos, rightPos, sizeEq⟩ := packedJoinAddress_sizes _ _ _ _ decoded
    rw [packedJoinAtOrdinalWith_eq_address, decoded, packedFactorProduct_append,
      ordinalConcatFactors_product, ordinalConcatFactors_product]
    simp only [Option.map_some, Option.getD_some]
    rw [address.eval_concat _ _ concat]
    simp only [ordinalFactorKey]
    rw [ordinalEncodedKeyAt_fuel_irrelevant width fields address.leftSize (blocks-1)
      address.leftSize (by omega) (by omega) address.leftIndex,
      ordinalEncodedKeyAt_fuel_irrelevant width fields address.rightSize (blocks-1)
      address.rightSize (by omega) (by omega) address.rightIndex]
  · contradiction

/-- Compare the factor indices before falling back to full packed evaluation. -/
def checkOrdinalConcatPair (fields : Array (Nat × Nat × Nat)) (blocks : Nat)
    (pair : Nat × Nat) : Bool :=
  match ordinalJoinConcatFactors fields blocks pair.1,
      ordinalJoinConcatFactors fields blocks pair.2 with
  | some source, some target => source == target
  | _, _ => false

theorem checkOrdinalConcatPair_sound (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks : Nat) (pair : Nat × Nat) (checked : checkOrdinalConcatPair fields blocks pair = true) :
    packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields (blocks-1)) pair.1 =
      packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields (blocks-1)) pair.2 := by
  simp only [checkOrdinalConcatPair] at checked
  split at checked
  · rename_i source target sourceFound targetFound
    rw [ordinalJoinConcatFactors_eval width fields blocks pair.1 source sourceFound,
      ordinalJoinConcatFactors_eval width fields blocks pair.2 target targetFound,
      beq_iff_eq.mp checked]
  · contradiction

/-- Check duplicates structurally when possible and evaluate the remaining pairs. -/
def checkOrdinalJoinDuplicatesWith (fields : Array (Nat × Nat × Nat)) (blocks : Nat)
    (join : Nat → Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun pair => checkOrdinalConcatPair fields blocks pair ||
    (join pair.1 == join pair.2)

theorem checkOrdinalJoinDuplicatesWith_sound (width blocks : Nat)
    (fields : Array (Nat × Nat × Nat)) (join : Nat → Nat)
    (agree : ∀ ordinal, join ordinal = packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt width fields (blocks-1)) ordinal)
    (pairs : List (Nat × Nat)) (checked : checkOrdinalJoinDuplicatesWith fields blocks join pairs = true) :
    checkDuplicateJoinOrdinals join pairs = true := by
  apply List.all_eq_true.mpr
  intro pair member
  have valid := List.all_eq_true.mp checked pair member
  simp only [Bool.or_eq_true] at valid
  rcases valid with structural | evaluated
  · apply beq_iff_eq.mpr
    rw [agree, agree]
    exact checkOrdinalConcatPair_sound width fields blocks pair structural
  · exact evaluated

def checkRecursiveJoinDuplicates (width blocks : Nat) (fields : Array (Nat × Nat × Nat))
    (pairs : List (Nat × Nat)) : Bool :=
  checkOrdinalJoinDuplicatesWith fields blocks
    (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt width fields (blocks-1))) pairs

theorem checkRecursiveJoinDuplicates_sound (width blocks : Nat)
    (fields : Array (Nat × Nat × Nat)) (pairs : List (Nat × Nat))
    (checked : checkRecursiveJoinDuplicates width blocks fields pairs = true) :
    checkDuplicateJoinOrdinals (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt width fields (blocks-1))) pairs = true :=
  checkOrdinalJoinDuplicatesWith_sound width blocks fields _ (fun _ => rfl) pairs checked

end A394819

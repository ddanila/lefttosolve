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

end A394819

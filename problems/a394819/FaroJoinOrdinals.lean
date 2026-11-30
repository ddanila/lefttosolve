import FaroPackedJoin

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

end A394819

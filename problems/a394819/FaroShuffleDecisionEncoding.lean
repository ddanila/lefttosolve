import FaroRootCheckpoint

namespace A394819

private def unpackWitness (code : Nat) : List (Nat × Nat × Nat) :=
  ([(3, 0), (6, 1), (8, 2)] : List (Nat × Nat)).filterMap fun (split, i) =>
    if (code >>> i) % 2 == 1 then
      some (split, (code >>> (3 + 12*i)) % 64, (code >>> (9 + 12*i)) % 64)
    else none

private def unpackDecision (dictionary code : Nat) : ConcatDecision × Nat :=
  let slot (shift : Nat) := (code >>> shift) % 512
  if code % 2 == 0 then
    let word := (dictionary >>> (40 * slot 1)) % (2^40)
    (.survives (unpackWitness word), code >>> 10)
  else if code % 4 == 1 then
    (.rejected 8 (slot 2, slot 11) (0, 0), code >>> 20)
  else
    let split := ([3, 6, 8] : List Nat)[((code >>> 2) % 4)]!
    (.rejected split (slot 4, slot 13) (slot 22, slot 31), code >>> 40)

/-- Decode a decision for each supplied key. A 40-bit dictionary slot contains a
mask for splits 3, 6, and 8, followed by pairs of six-bit conflict positions.
The decision stream uses 10 bits for a dictionary reference, 20 for
a split-eight rejection with right position zero, and 40 for other rejections. -/
def decodeShuffleDecisionBatch (dictionary : Nat) (keys : List Nat) (payload : Nat) : List (Nat × ConcatDecision) :=
  (keys.foldl (fun (acc, rest) key =>
    let (decision, next) := unpackDecision dictionary rest
    ((key, decision) :: acc, next)) ([], payload)).1.reverse

end A394819

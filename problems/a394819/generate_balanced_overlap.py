"""Emit a Lean kernel certificate for the two balanced nine-block shuffle roots."""

import argparse
from itertools import product

from check import canonical, faro, patterns
from generate_checkpoint import emit_checkpoint


CHUNK_SIZE = 32


def shuffle_output(left, right, offset):
    return canonical(faro(left, bytes(label + offset for label in right)))


def overlap_batches(width):
    lefts = sorted(patterns(3, width))
    rights = sorted(patterns(6, width))
    other = {shuffle_output(right, left, 6) for right, left in product(rights, lefts)}
    return [
        [
            sum(
                shuffle_output(left, right, 3) in other
                for right in rights[start : start + CHUNK_SIZE]
            )
            for start in range(0, len(rights), CHUNK_SIZE)
        ]
        for left in lefts
    ]


def emit_balanced_overlap(w):
    data = overlap_batches(w)
    total = sum(map(sum, data))
    print("import FaroRootCheckpoint")
    emit_checkpoint(w, 6, CHUNK_SIZE, packed=True, modulus=3)
    print(f"""
namespace BalancedOverlap{w}
open FaroCheckpoint{w}
open A394819
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def lefts := (checkpoint[3]!).map (unpackWord {3*w})
def rights := (checkpoint[6]!).map (unpackWord {6*w})
def left (row : Nat) := [lefts[row]!]
def score (row : Nat) (rightBatch : List (List Nat)) :=
  rootOverlapOn {w} 3 6 3 true true (left row) rightBatch rights lefts
""")
    for chunk in range(len(data[0])):
        print(f"def batch{chunk} := row6Chunk{chunk}.map (unpackWord {6*w})")
    batches = ", ".join(f"batch{i}" for i in range(len(data[0])))
    print(f"def batches := [{batches}]")
    for row, scores in enumerate(data):
        for chunk, count in enumerate(scores):
            print(f"theorem check_{row}_{chunk} : score {row} batch{chunk} = {count} := by decide +kernel")
    print(f"""theorem batches_eq_rights : batches.flatten = rights := by
  have hkeys : checkpoint[6]! =
      [{", ".join(f"row6Chunk{i}" for i in range(len(data[0])))}].flatten := by
    unfold FaroCheckpoint{w}.checkpoint FaroCheckpoint{w}.chunks
    simp only [getElem!_def, Array.getElem?_map]
    rfl
  unfold rights
  rw [hkeys, List.map_flatten]
  rfl
theorem lefts_eq_rows : lefts = ([0, 1, 2, 3, 4, 5].map left).flatten := by decide +kernel""")
    for row, scores in enumerate(data):
        checks = ", ".join(f"check_{row}_{i}" for i in range(len(data[0])))
        print(f"""theorem row_{row} : score {row} rights = {sum(scores)} := by
  rw [← batches_eq_rights]
  unfold score
  rw [rootOverlapOn_flatten_rights]
  change (batches.map (score {row})).sum = {sum(scores)}
  simp only [batches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, {checks}]
  decide""")
    print(f"""theorem balanced_checkpoint_count : rootOverlapOn {w} 3 6 3 true true lefts rights rights lefts = {total} := by
  calc
    _ = rootOverlapOn {w} 3 6 3 true true
        ([0, 1, 2, 3, 4, 5].map left).flatten rights rights lefts :=
      congrArg (fun xs => rootOverlapOn {w} 3 6 3 true true xs rights rights lefts) lefts_eq_rows
    _ = (([0, 1, 2, 3, 4, 5].map left).map (fun xs =>
          rootOverlapOn {w} 3 6 3 true true xs rights rights lefts)).sum :=
      rootOverlapOn_flatten_lefts {w} 3 6 3 true true rights rights lefts _
    _ = {total} := by
      rw [List.map_map]
      change ([0, 1, 2, 3, 4, 5].map (fun row => score row rights)).sum = {total}
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        row_0, row_1, row_2, row_3, row_4, row_5]
      decide


private theorem row3Perm : lefts.Perm (patternTable {w} 3)[3]! := by
  apply checkpoint_decode_perm (width := {w}) (n := 3) (by decide) (by decide) (by decide)
  · decide +kernel
  · intro key
    rw [← packedJoinTable_entry {w} 6 3 (by decide)]
    exact (certifiedRows 3 key).symm

private theorem row6Perm : rights.Perm (patternTable {w} 6)[6]! := by
  apply checkpoint_decode_perm (width := {w}) (n := 6) (by decide) (by decide) (by decide)
  · decide +kernel
  · intro key
    exact (certifiedRows 6 key).symm

theorem balanced_overlap_{w} : (rootOverlap {w} 3 6 6 3 true true).length = {total} := by
  rw [← rootOverlapOn_eq_length {w} 3 6 6 3 true true (by decide) (by decide) (by decide)
    row3Perm row6Perm row6Perm row3Perm]
  exact balanced_checkpoint_count

theorem balanced_intersection_{w} :
    ((↑(rootWords {w} 3 6 true).toFinset : Set (List Nat)) ∩
      ↑(rootWords {w} 6 3 true).toFinset).encard = {total} := by
  rw [rootOverlap_length (width := {w}) (i := 3) (j := 6) (k := 6) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    true true (by decide) (by decide), balanced_overlap_{w}] <;> rfl

end BalancedOverlap{w}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(6, 7))
    emit_balanced_overlap(parser.parse_args().width)

"""Emit a packed Faro checkpoint with independently checked child rectangles."""

import argparse
from itertools import product

from check import canonical, faro, patterns
from generate_checkpoint import emit_checkpoint, encode_chunk


def pack(word):
    return sum(label << (4 * i) for i, label in enumerate(word))


def rectangle_words(i, j, lefts, rights):
    can_shuffle = i % j == 0 or j % i == 0
    output = set()
    for left, right in product(lefts, rights):
        shifted = bytes(label + i for label in right)
        output.add(left + shifted)
        if can_shuffle:
            output.add(canonical(faro(left, shifted)))
    return sorted(output, key=pack)


def rectangle_data(blocks, rows):
    for i in range(1, blocks):
        j = blocks - i
        for (l, lefts), (r, rights) in product(enumerate(rows[i]), enumerate(rows[j])):
            yield i, j, l, r, rectangle_words(i, j, lefts, rights)


def emit_rectangles(width, blocks, rows):
    n = blocks - 2
    inputs, outputs, checks = [], [], []
    for i, j, l, r, words in rectangle_data(blocks, rows):
        name = f"rect_{blocks}_{i}_{l}_{r}"
        expr = f"packedRectangle {width} {i} {j} row{i}Chunk{l} row{j}Chunk{r}"
        print(f"private def {name} := decodePackedKeyChunk "
              f"{blocks * width} {len(words)} {encode_chunk(words)}")
        print(f"private theorem check_{name} : {expr} = {name} := by decide +kernel")
        inputs.append(expr)
        outputs.append(name)
        checks.append(f"check_{name}")

    print(f"private def rectangles{blocks} : List (List Nat) := [{', '.join(outputs)}]")
    print(f"""private theorem rectangles{blocks}_checked :
    packedRectangles chunks {n} {width} = rectangles{blocks} := by
  change [{", ".join(inputs)}] = _
  simp only [{", ".join(checks)}]
  rfl""")



def emit_row(width, blocks, rows, modulus):
    emit_rectangles(width, blocks, rows)
    n = blocks - 2
    for bucket in range(modulus):
        print(f"""private theorem bucket_{blocks}_{bucket} :
    checkpointBucket rectangles{blocks}.flatten {modulus} {bucket} =
      checkpointBucket checkpoint[{blocks}]! {modulus} {bucket} := by
  decide +kernel""")

    print(f"""private theorem row{blocks}_checked :
    ∀ key : Nat, key ∈ packedCandidates checkpoint {n} {width} ↔ key ∈ checkpoint[{blocks}]! := by
  apply checkpointRow_of_rectangle_buckets chunks {n} {width} checkpoint coverage
    rectangles{blocks} rectangles{blocks}_checked _ {modulus} (by decide)
  intro b hb
  have checked (i : Fin {modulus}) :
      checkpointBucket rectangles{blocks}.flatten {modulus} i.val =
        checkpointBucket checkpoint[{blocks}]! {modulus} i.val := by
    fin_cases i""")
    for bucket in range(modulus):
        print(f"    · exact bucket_{blocks}_{bucket}")
    print("  exact checked ⟨b, hb⟩")


def emit(width, blocks, chunk_size, modulus, count_only, merge_count, partition_count):
    bound = blocks - 1 if count_only else blocks
    rows = [[]]
    for n in range(1, bound + 1):
        words = sorted(patterns(n, width))
        rows.append([words[i:i + chunk_size] for i in range(0, len(words), chunk_size)])
    print("import FaroPackedKeyUnion" if merge_count or partition_count else "import FaroPackedRectangles")
    emit_checkpoint(width, bound, chunk_size, packed=True)
    print(f"""
namespace FaroCheckpoint{width}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coverage (i : Nat) : (chunks[i]!).flatten = checkpoint[i]! := by
  unfold checkpoint
  simp only [getElem!_def, Array.getElem?_map]
  cases chunks[i]? <;> rfl
""")
    for block_count in range(2, bound + 1):
        emit_row(width, block_count, rows, modulus)
    print(f"""theorem rectangleCertifiedRows : ∀ i key : Nat,
    key ∈ (packedJoinTable {width} {bound})[i]! ↔ key ∈ checkpoint[i]! := by
  apply packedCheckpoint_valid {width} {bound} checkpoint (by decide +kernel)
    (by decide +kernel) (fun _ => by decide +kernel)
  intro k hk
  have checked (i : Fin {bound-1}) : ∀ key : Nat,
      key ∈ packedCandidates checkpoint i.val {width} ↔ key ∈ checkpoint[i.val+2]! := by
    fin_cases i""")
    for block_count in range(2, bound + 1):
        print(f"    · exact row{block_count}_checked")
    print("  exact checked ⟨k, by omega⟩")
    if partition_count:
        emit_partition_count(width, blocks, rows, modulus)
    elif count_only:
        emit_count(width, blocks, rows, modulus, merge_count)
    print(f"end FaroCheckpoint{width}")


def emit_count(width, blocks, rows, modulus, merge_count):
    emit_rectangles(width, blocks, rows)
    words = patterns(blocks, width)
    if merge_count and modulus == 1:
        print(f"""private theorem countMerged :
    (sortedRectangleUnion rectangles{blocks}).length = {len(words)} := by
  decide +kernel

theorem packedCount : packedJoinCount {blocks} {width} = {len(words)} :=
  (packedJoinCount_eq_sortedRectangles chunks {width} {blocks - 2} checkpoint
    coverage rectangleCertifiedRows rectangles{blocks} rectangles{blocks}_checked).trans countMerged
""")
        return
    counts = [0] * modulus
    for word in words:
        counts[pack(word) % modulus] += 1
    if merge_count:
        bucket_expr = f"sortedRectangleBucket rectangles{blocks}"
        count_theorem = "packedJoinCount_eq_sortedRectangleBuckets"
    else:
        bucket_expr = f"checkpointBucket rectangles{blocks}.flatten"
        count_theorem = "packedJoinCount_eq_rectangleBuckets"
    for bucket, count in enumerate(counts):
        print(f"""private theorem count_{bucket} :
    ({bucket_expr} {modulus} {bucket}).length = {count} := by
  decide +kernel""")
    checks = ", ".join(f"count_{i}" for i in range(modulus))
    print(f"""theorem packedCount : packedJoinCount {blocks} {width} = {len(words)} := by
  have hc := {count_theorem} chunks {width} {blocks - 2} {modulus}
    (by decide) checkpoint coverage rectangleCertifiedRows rectangles{blocks} rectangles{blocks}_checked
  refine hc.trans ?_
  norm_num [Finset.sum_range_succ, {checks}]
""")


def emit_residue(width, blocks, rectangles, modulus, bucket):
    inputs, outputs, checks = [], [], []
    for i, j, l, r, words in rectangles:
        keys = [word for word in words if pack(word) % modulus == bucket]
        expr = f"packedRectangleResidue {width} {i} {j} {modulus} {bucket} row{i}Chunk{l} row{j}Chunk{r}"
        if keys:
            name = f"res_{bucket}_{i}_{l}_{r}"
            value = f"decodePackedKeyChunk {blocks * width} {len(keys)} {encode_chunk(keys)}"
            print(f"private def {name} := {value}")
        else:
            name = "[]"
        check = f"check_res_{bucket}_{i}_{l}_{r}"
        print(f"private theorem {check} : {expr} = {name} := by decide +kernel")
        inputs.append(expr)
        outputs.append(name)
        checks.append(check)
    print(f"""private def residue{bucket} : List (List Nat) := [{", ".join(outputs)}]

private theorem residue{bucket}_checked :
    packedRectanglesResidue chunks {blocks-2} {width} {modulus} {bucket} = residue{bucket} := by
  change [{", ".join(inputs)}] = _
  simp only [{", ".join(checks)}]
  rfl""")


def emit_partition_count(width, blocks, rows, modulus):
    rectangles = list(rectangle_data(blocks, rows))
    words = patterns(blocks, width)
    for bucket in range(modulus):
        emit_residue(width, blocks, rectangles, modulus, bucket)
        count = sum(pack(word) % modulus == bucket for word in words)
        print(f"""private theorem count_{bucket} :
    (sortedRectangleUnion residue{bucket}).length = {count} := by decide +kernel""")
    residues = ", ".join(f"residue{i}" for i in range(modulus))
    print(f"""private def residues (b : Nat) : List (List Nat) := [{residues}][b]!

private theorem residues_checked (b : Nat) (hb : b < {modulus}) :
    packedRectanglesResidue chunks {blocks-2} {width} {modulus} b = residues b := by
  have checked (i : Fin {modulus}) :
      packedRectanglesResidue chunks {blocks-2} {width} {modulus} i.val = residues i.val := by
    fin_cases i""")
    for bucket in range(modulus):
        print(f"    · exact residue{bucket}_checked")
    print(f"""  exact checked ⟨b, hb⟩

theorem packedCount : packedJoinCount {blocks} {width} = {len(words)} := by
  refine (packedJoinCount_eq_certifiedResidues chunks {width} {blocks-2} {modulus}
    (by decide) checkpoint coverage rectangleCertifiedRows residues residues_checked).trans ?_
  norm_num [Finset.sum_range_succ, residues, {", ".join(f"count_{i}" for i in range(modulus))}]
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(6, 7))
    parser.add_argument("blocks", type=int, choices=range(2, 9))
    parser.add_argument("--chunk-size", type=int, default=32)
    parser.add_argument("--modulus", type=int, default=7)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--count-only", action="store_true")
    mode.add_argument("--merge-count", action="store_true")
    mode.add_argument("--partition-count", action="store_true")
    args = parser.parse_args()
    if args.chunk_size < 1 or args.modulus < 1:
        parser.error("chunk size and modulus must be positive")
    count_only = args.count_only or args.merge_count or args.partition_count
    if count_only and args.blocks < 3:
        parser.error("count mode requires at least three blocks")
    emit(args.width, args.blocks, args.chunk_size, args.modulus, count_only, args.merge_count, args.partition_count)

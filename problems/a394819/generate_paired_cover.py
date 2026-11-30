"""Emit a Lean cover certificate for the paired Faro table at widths six and seven."""

import argparse
from itertools import product

from check import canonical, faro, patterns
from check_width_classes import tree_images
from generate_checkpoint import encode_chunk
from generate_rectangle_checkpoint import pack
from pair_dictionary import base64_nat, emit_dictionary_row


def emit_pair_bucket(name, pairs, literal_keys):
    print(f"private def {name} : List PackedPair :=")
    if literal_keys:
        keys = [f"({pack(left):#x}, {pack(right):#x})" for left, right in pairs]
        print("  [" + ", ".join(keys) + "]")
        return
    for side in range(2):
        words = [pair[side] for pair in pairs]
        dot = ".zip" if side == 0 else ""
        print(f"  (decodePackedKeyChunk {len(words[0])} {len(words)} {encode_chunk(words)}){dot}")


def split_slots(i, j, rows):
    lefts = [pair for bucket in rows[i] for pair in bucket]
    rights = [pair for bucket in rows[j] for pair in bucket]
    return rectangle_slots(i, j, lefts, rights, rows[i + j])


def rectangle_slots(i, j, lefts, rights, targets):
    positions = {pair: slot for bucket in targets for slot, pair in enumerate(bucket)}
    can_shuffle = i % j == 0 or j % i == 0
    slots = []
    for left, right in product(lefts, rights):
        shifted = tuple(bytes(label + i for label in word) for word in right)
        slots.append(positions[tuple(a + b for a, b in zip(left, shifted, strict=True))])
        if can_shuffle:
            slots.append(positions[tuple(canonical(faro(a, b)) for a, b in zip(left, shifted, strict=True))])
    radix = max(2, max(map(len, targets)))
    return radix, len(slots), encode_slots(radix, slots)


def encode_slots(radix, slots):
    payload = 0
    for slot in reversed(slots):
        payload = payload * radix + slot
    return payload


def emit_rectangle_split(width, right_width, i, j, rows, modulus, size, dictionary_keys):
    blocks = i + j
    lefts = [pair for bucket in rows[i] for pair in bucket]
    rights = [pair for bucket in rows[j] for pair in bucket]
    if len(lefts) <= len(rights):
        left_size = min(size, len(lefts))
        right_size = min(size * size // left_size, len(rights))
    else:
        right_size = min(size, len(rights))
        left_size = min(size * size // right_size, len(lefts))
    left_count = (len(lefts) + left_size - 1) // left_size
    right_count = (len(rights) + right_size - 1) // right_size
    payloads = []
    for l, r in product(range(left_count), range(right_count)):
        radix, count, payload = rectangle_slots(
            i, j, lefts[l*left_size:(l+1)*left_size],
            rights[r*right_size:(r+1)*right_size], rows[blocks]
        )
        encoded = f'"{base64_nat(payload)}"' if dictionary_keys else f"{payload:#x}"
        payloads.append(f"({count}, {encoded})")
    payload_type = "String" if dictionary_keys else "Nat"
    number = "pairBase64Nat spec.2" if dictionary_keys else "spec.2"
    name = f"slots_{blocks}_{i}"
    print(f"""private def {name} : Array (List Nat) :=
  (#[{", ".join(payloads)}] : Array (Nat × {payload_type})).map fun spec =>
    decodePairSlots {radix} spec.1 ({number})

private theorem split_{blocks}_{i} :
    pairSplitCovered {width} {right_width} {i} {j} {modulus} chunks (buckets {blocks}) = true := by
  apply pairSplitCovered_of_rectangles {width} {right_width} {i} {j} {modulus}
    chunks (buckets {blocks}) {left_size} {right_size} {left_count} {right_count}
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  intro li hli ri hri
  apply pairChunkCovered_of_slots {width} {right_width} {i} {j} {modulus}
    _ _ _ {name}[li*{right_count}+ri]!
  interval_cases li
  all_goals interval_cases ri
  all_goals decide +kernel""")


def emit_cover(bound, modulus, literal_keys, reverse, split_checks, rotation_splits, witness_slots, reindex_rotation, dictionary_keys, rectangle_size):
    width, right_width = (7, 6) if reverse else (6, 7)
    namespace = f"FaroCover{width}To{right_width}N{bound}"
    if reindex_rotation:
        print("import FaroPackedPairReindex")
    else:
        print("import FaroEightSplitBuckets" if rotation_splits else "import FaroPackedPairCoverage")
    if witness_slots or reindex_rotation:
        print("import FaroPackedPairWitness")
    if dictionary_keys or reindex_rotation:
        print("import FaroPairDictionary")
    rows = [[]]
    print(f"import FaroPackedCheckpoint\nopen A394819\nnamespace {namespace}\nset_option maxRecDepth 100000")
    for n in range(1, bound + 1):
        buckets = [set() for _ in range(modulus)]
        for left, right in tree_images(n):
            if reverse:
                left, right = right, left
            pair = canonical(left), canonical(right)
            buckets[pack(pair[1]) % modulus].add(pair)
        ordered_buckets = [
            sorted(pairs, key=lambda pair: (pack(pair[1]), pack(pair[0]))) for pairs in buckets
        ]
        rows.append(ordered_buckets)
        if dictionary_keys:
            emit_dictionary_row(n, ordered_buckets)
        else:
            names = []
            for b, ordered in enumerate(ordered_buckets):
                name = f"bucket{n}_{b}" if ordered else "[]"
                if ordered:
                    emit_pair_bucket(name, ordered, literal_keys)
                names.append(name)
            print(f"private def buckets{n} : Array (List PackedPair) := #[{', '.join(names)}]")

    print("private def buckets : Nat → Array (List PackedPair)")
    for n in range(1, bound + 1):
        print(f"  | {n} => buckets{n}")
    print(f"""  | _ => #[]

private def chunks := pairBucketChunks {bound} buckets
set_option maxHeartbeats 0

""")
    if split_checks:
        for blocks in range(2, bound + 1):
            for i in range(1, blocks):
                j = blocks - i
                if rectangle_size and blocks == bound:
                    emit_rectangle_split(width, right_width, i, j, rows, modulus,
                                         rectangle_size, dictionary_keys)
                    continue
                print(f"""private theorem split_{blocks}_{i} :
    pairSplitCovered {width} {right_width} {i} {j} {modulus}
      chunks (buckets {blocks}) = true :=""")
                if witness_slots:
                    radix, count, payload = split_slots(i, j, rows)
                    value = f'pairBase64Nat "{base64_nat(payload)}"' if dictionary_keys else f"{payload:#x}"
                    print(f"""  pairSplitCovered_of_slots {width} {right_width} {i} {j} {modulus}
    chunks (buckets {blocks}) (decodePairSlots {radix} {count} ({value})) (by decide +kernel)""")
                else:
                    print("  by decide +kernel")
    print(f"""private theorem covered (n : Nat) (hn : n+2 ≤ {bound}) :
    pairRowCovered {width} {right_width} n {modulus} chunks (buckets (n+2)) = true := by
  have h : n ≤ {bound-2} := by omega""")
    if split_checks:
        print("  apply pairRowCovered_of_splits\n  intro k hk\n  interval_cases n")
        for blocks in range(2, bound + 1):
            print("  · interval_cases k")
            for i in range(1, blocks):
                print(f"    · exact split_{blocks}_{i}")
    else:
        print("  interval_cases n <;> decide +kernel")
    print(f"""
private theorem certified : ∀ i ≤ {bound}, ∀ key ∈ (packedPairTable {width} {right_width} i)[i]!,
    key ∈ (buckets i)[key.2 % {modulus}]! :=
  packedPairTable_bucket_checkpoint {width} {right_width} {modulus} {bound} chunks buckets (by decide +kernel)
    (fun i hi key hm => mem_pairBucketChunks {bound} i hi buckets _ key hm)
    (fun n hn => (pairRowCovered_spec {width} {right_width} n {modulus} chunks (buckets (n+2))).mp (covered n hn))

""")
    if reindex_rotation:
        emit_reindex_rotation(rows[8], modulus, literal_keys)
    elif rotation_splits:
        emit_split_conditions(modulus)
    else:
        print(f"""theorem rightUnique : PairedRightUnique {width} {right_width} {bound} := by
  apply packedPairTable_rightUnique_of_buckets (by decide) (by decide) (by decide) (by decide)
    (modulus := {modulus}) (by decide) (buckets {bound}) _ (certified {bound} (by decide))
  intro b hb
  interval_cases b <;> decide +kernel""")
    print(f"\nend {namespace}")


def emit_rotation_keys():
    first, short, last = (bytes([label]) * 6 for label in (5, 6, 7))
    rotation_keys = [
        pack(canonical(first + faro(short, body + last)))
        for body in sorted(patterns(5, 6))
    ]
    literals = ", ".join(f"{key:#x}" for key in rotation_keys)
    print(f"""private def allowed : List Nat := [{literals}]

private theorem allowed_ok : allowed = eightRotationKeys := by decide +kernel""")

def emit_split_conditions(modulus):
    emit_rotation_keys()
    print(f"""private theorem buckets_safe (b : Nat) (hb : b < {modulus}) :
    pairBucketSplitsSafe allowed buckets8[b]! = true := by
  interval_cases b <;> decide +kernel

theorem splitConditions :
    (∀ a, (pairedNeighbors 6 7 8 a).length ≤ 2) ∧
    (∀ a b c, b ≠ c → PairedPatterns 6 7 8 (a,b) →
      PairedPatterns 6 7 8 (a,c) → a ∈ eightBlockRotationImage) :=
  eightBlock_splitConditions_of_buckets (modulus := {modulus}) (by decide)
    buckets8 allowed allowed_ok buckets_safe (certified 8 (by decide))""")


def emit_reindex_rotation(forward, modulus, literal_keys):
    stride = max(map(len, forward))
    radix = max(2, stride * modulus)
    refs = [[] for _ in forward]
    for source, pairs in enumerate(forward):
        for slot, (left, _) in enumerate(pairs):
            refs[pack(left) % modulus].append(stride * source + slot)
    if literal_keys:
        references = f"#[{', '.join(map(str, refs))}]"
    else:
        specs = [f'({len(row)}, "{base64_nat(encode_slots(radix, row))}")' for row in refs]
        references = (f"(#[{', '.join(specs)}] : Array (Nat × String)).map fun spec =>\n"
                      f"    decodePairSlots {radix} spec.1 (pairBase64Nat spec.2)")
    print(f"""
private def references : Array (List Nat) := {references}
private def reversedBuckets := reindexedPairBuckets {stride} buckets8 references
""")
    emit_rotation_keys()
    print(f"""private theorem lengths_ok (b : Nat) (hb : b < {modulus}) :
    buckets8[b]!.length ≤ {stride} := by
  interval_cases b <;> decide +kernel

private theorem reindex_ok (b : Nat) (hb : b < {modulus}) :
    pairReindexCovered {modulus} {stride} b buckets8 references = true := by
  interval_cases b <;> decide +kernel

private theorem forward_sorted (b : Nat) (hb : b < {modulus}) :
    rightKeysIncreasing buckets8[b]! = true := by
  interval_cases b <;> decide +kernel

private theorem reverse_safe (b : Nat) (hb : b < {modulus}) :
    pairBucketSplitsSafe allowed reversedBuckets[b]! = true := by
  rw [reversedBuckets, reindexedPairBuckets_entry]
  interval_cases b <;> decide +kernel

theorem countDifference : patternCount 8 7 = patternCount 8 6 + 86 :=
  eightBlock_count_difference_of_reindex (modulus := {modulus}) (stride := {stride})
    (by decide) (by decide) buckets8 references allowed allowed_ok lengths_ok
    reindex_ok forward_sorted reverse_safe (certified 8 (by decide))
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=int, choices=range(2, 9))
    parser.add_argument("--modulus", type=int, default=17)
    encoding = parser.add_mutually_exclusive_group()
    encoding.add_argument("--literal-keys", action="store_true")
    encoding.add_argument("--dictionary-keys", action="store_true")
    parser.add_argument("--reverse", action="store_true", help="certify uniqueness over width six")
    parser.add_argument("--split-checks", action="store_true")
    parser.add_argument("--rotation-splits", action="store_true",
                        help="check the eight-block rotation splits over width six")
    parser.add_argument("--witness-slots", action="store_true",
                        help="check each split using proposed bucket positions")
    parser.add_argument("--reindex-rotation", action="store_true",
                        help="derive the reverse eight-block cover using forward-table references")
    parser.add_argument("--rectangle-size", type=int,
                        help="check final splits in rectangles of at most this size squared child pairs")
    args = parser.parse_args()
    if args.modulus < 1:
        parser.error("modulus must be positive")
    if args.rotation_splits and (args.blocks != 8 or not args.reverse):
        parser.error("rotation splits require eight blocks and --reverse")
    if args.reindex_rotation and (args.blocks != 8 or args.reverse):
        parser.error("reindexed rotation checks require eight blocks and forward order")
    if args.rectangle_size is not None and args.rectangle_size < 1:
        parser.error("rectangle size must be positive")
    use_witnesses = args.witness_slots or args.rectangle_size is not None
    emit_cover(args.blocks, args.modulus, args.literal_keys, args.reverse,
               args.split_checks or use_witnesses, args.rotation_splits, use_witnesses,
               args.reindex_rotation, args.dictionary_keys, args.rectangle_size)

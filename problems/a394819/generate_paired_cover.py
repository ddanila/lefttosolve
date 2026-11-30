"""Emit a Lean cover certificate for the paired Faro table at widths six and seven."""

import argparse

from check import canonical
from check_width_classes import tree_images
from generate_checkpoint import encode_chunk
from generate_rectangle_checkpoint import pack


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


def emit_cover(bound, modulus, literal_keys):
    print("import FaroPackedPairCoverage\nimport FaroPackedCheckpoint\nopen A394819")
    for n in range(1, bound + 1):
        buckets = [set() for _ in range(modulus)]
        for left, right in tree_images(n):
            pair = canonical(left), canonical(right)
            buckets[pack(pair[1]) % modulus].add(pair)
        names = []
        for b, pairs in enumerate(buckets):
            name = f"bucket{n}_{b}" if pairs else "[]"
            if pairs:
                ordered = sorted(pairs, key=lambda pair: (pack(pair[1]), pack(pair[0])))
                emit_pair_bucket(name, ordered, literal_keys)
            names.append(name)
        print(f"private def buckets{n} : Array (List PackedPair) := #[{', '.join(names)}]")

    print("private def buckets : Nat → Array (List PackedPair)")
    for n in range(1, bound + 1):
        print(f"  | {n} => buckets{n}")
    print(f"""  | _ => #[]

private def chunks := pairBucketChunks {bound} buckets
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem covered (n : Nat) (hn : n+2 ≤ {bound}) :
    pairRowCovered 6 7 n {modulus} chunks (buckets (n+2)) = true := by
  have h : n ≤ {bound-2} := by omega
  interval_cases n <;> decide +kernel

private theorem certified : ∀ i ≤ {bound}, ∀ key ∈ (packedPairTable 6 7 i)[i]!,
    key ∈ (buckets i)[key.2 % {modulus}]! :=
  packedPairTable_bucket_checkpoint 6 7 {modulus} {bound} chunks buckets (by decide +kernel)
    (fun i hi key hm => mem_pairBucketChunks {bound} i hi buckets _ key hm)
    (fun n hn => (pairRowCovered_spec 6 7 n {modulus} chunks (buckets (n+2))).mp (covered n hn))

theorem rightUnique : PairedRightUnique 6 7 {bound} := by
  apply packedPairTable_rightUnique_of_buckets (by decide) (by decide) (by decide) (by decide)
    (modulus := {modulus}) (by decide) (buckets {bound}) _ (certified {bound} (by decide))
  intro b hb
  interval_cases b <;> decide +kernel""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=int, choices=range(2, 9))
    parser.add_argument("--modulus", type=int, default=17)
    parser.add_argument("--literal-keys", action="store_true")
    args = parser.parse_args()
    if args.modulus < 1:
        parser.error("modulus must be positive")
    emit_cover(args.blocks, args.modulus, args.literal_keys)

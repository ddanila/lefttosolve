"""Emit the grouped nine-block data for the asymmetric Faro certificate."""

import argparse

from generate_ordinal_certificate import encode_deltas, ordinal_certificate


def representative_chunks(representatives):
    size = 24
    for start in range(0, len(representatives) - 1, size):
        first, *rest = representatives[start:start + size + 1]
        yield f"repChunk {first} {len(rest)} {encode_deltas(rest, first):#x}"


def duplicate_chunks(duplicates):
    size = 48
    for start in range(0, len(duplicates), size):
        batch = duplicates[start:start + size]
        first, last = batch[0][0], batch[-1][0]
        targets = sum(target << (16 * index) for index, (_, target) in enumerate(batch))
        yield f"dupChunk {first} {last - first + 1} {len(batch)} {targets:#x}"


def emit(width):
    children = f"FaroNineRecursiveChildrenW{width}"
    namespace = f"FaroCompactRootGroupsW{width}"
    count, reps, duplicates = ordinal_certificate(9, width)
    print(f"import {children}\n\nopen A394819 {children}\nnamespace {namespace}\n")
    print(f"def eval := packedJoinAtOrdinalWith {width} 9 (ordinalEncodedRowSize fields)")
    print(f"  (ordinalEncodedKeyAt {width} fields 8)\n")

    if width == 6:
        print("def repChunk (first count payload : Nat) : List Nat :=")
        print("  first :: decodeOrdinalDeltas count first payload\n")
        entries = list(representative_chunks(reps))
        group_size = 10
    else:
        if count > 2**16:
            raise ValueError("duplicate target does not fit its 16-bit field")
        mask = sum(1 << ordinal for ordinal, _ in duplicates)
        print(f"def sourceMask : Nat := {mask:#x}\n")
        print("def dupChunk (first span count payload : Nat) : List (Nat × Nat) :=")
        print("  (((List.range span).map (· + first)).filter sourceMask.testBit).zip")
        print("    (decodeOrdinalFields 16 count payload)\n")
        entries = list(duplicate_chunks(duplicates))
        group_size = 5

    groups = []
    for start in range(0, len(entries), group_size):
        name = f"group{start // group_size}"
        groups.append(name)
        chunk_terms = ",\n  ".join(entries[start:start + group_size])
        print(f"def {name} := [\n  {chunk_terms}]")
    print(f"\ndef groups := [{', '.join(groups)}]")
    print("def chunks := groups.flatten")
    print(f"\nend {namespace}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(6, 7))
    emit(parser.parse_args().width)

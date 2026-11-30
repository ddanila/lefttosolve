"""Emit the compact width-seven child-row witnesses and mask checks."""

import argparse

from generate_ordinal_certificate import encode_pairs, ordinal_certificate


def emit():
    print("import FaroNineRecursiveChildrenW7")
    print("import FaroOrdinalBridge\n")
    print("open A394819 FaroNineRecursiveChildrenW7")
    print("namespace FaroRecursiveWidthSevenData\n")
    print("def rowReps (b : Nat) :=")
    print("  decodeOrdinalFields (fields[b]!).2.1 (fields[b]!).1 (fields[b]!).2.2\n")

    size = 96
    for blocks in range(2, 9):
        count, _, duplicates = ordinal_certificate(blocks, 7)
        bits = (count - 1).bit_length()
        chunks = []
        for start in range(0, len(duplicates), size):
            batch = duplicates[start:start + size]
            name = f"pairs{blocks}_{start}"
            chunks.append(name)
            payload = encode_pairs(batch, bits)
            print(f"def {name} :=")
            print(f"  (decodeOrdinalFields {2 * bits} {len(batch)} {payload:#x}).map")
            print(f"    fun code => (code % {1 << bits}, code >>> {bits})")
        print(f"def chunks{blocks} : List (List (Nat × Nat)) := [{', '.join(chunks)}]")
        print("set_option maxRecDepth 100000 in")
        print("set_option maxHeartbeats 0 in")
        print(f"theorem masks{blocks} :")
        mask = (1 << count) - 1
        print(f"    (joinOrdinalMask (rowReps {blocks}) |||")
        print(f"      joinOrdinalMask (chunks{blocks}.flatten.map Prod.fst)) = {mask:#x} ∧")
        print(f"    (joinOrdinalMask (rowReps {blocks}) |||")
        print(f"      joinOrdinalMask (chunks{blocks}.flatten.map Prod.snd)) =")
        print(f"      joinOrdinalMask (rowReps {blocks}) := by decide +kernel\n")
    print("end FaroRecursiveWidthSevenData")


def emit_cached_batch(blocks, start):
    _, _, duplicates = ordinal_certificate(blocks, 7)
    if start < 0 or start % 96 or start >= len(duplicates):
        raise ValueError("batch offset must identify a generated duplicate batch")
    namespace = f"FaroRecursiveWidthSevenB{blocks}C{start}"
    print(f"""import FaroRecursiveWidthSevenData
import FaroConcatFactors
import FaroWidthSevenCache

open A394819 FaroNineRecursiveChildrenW7 FaroRecursiveWidthSevenData
namespace {namespace}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 {blocks} (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields {blocks-1})) pairs{blocks}_{start} = true := by
  have equal := funext (FaroWidthSevenCache.join_eq {blocks})
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 {blocks} fields _ (FaroWidthSevenCache.join_eq {blocks})
    pairs{blocks}_{start} (by decide +kernel)

end {namespace}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached-batch", type=int, nargs=2, metavar=("BLOCKS", "OFFSET"),
                        help="emit the verification proof for one width-seven batch")
    args = parser.parse_args()
    if args.cached_batch is None:
        emit()
    else:
        blocks, start = args.cached_batch
        if not 3 <= blocks <= 8:
            parser.error("batch block count must be between 3 and 8")
        try:
            emit_cached_batch(blocks, start)
        except ValueError as error:
            parser.error(str(error))

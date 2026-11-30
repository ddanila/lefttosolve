"""Emit the compact width-seven child-row witnesses and mask checks."""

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


if __name__ == "__main__":
    emit()

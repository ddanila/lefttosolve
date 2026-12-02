"""Render a binary A284516 certificate as Lean tables and child-bound proofs."""

import argparse
import struct
from pathlib import Path


def decode(data):
    offset = 0

    def read(count):
        nonlocal offset
        values = struct.unpack_from(f"<{count}H", data, offset)
        offset += 2 * count
        return values

    layers = []
    previous_count = 1
    for layer in range(10):
        count, = read(1)
        rows = [read(2 * layer + 3) for _ in range(count)]
        if any(child > previous_count for row in rows for child in row):
            raise ValueError(f"child out of bounds at layer {layer}")
        layers.append(rows)
        previous_count = count
    root, = read(1)
    if not 0 < root <= previous_count or offset != len(data):
        raise ValueError("invalid root or trailing certificate data")
    return layers, root


def emit(layers, root):
    print("import DiagramPreimage\n\nnamespace A284516Certificate")
    print("open DiagramPreimage DiagramPreimage.Replay")
    previous_count = 1
    for layer, rows in enumerate(layers):
        name = f"layer{layer}"
        predicate = f"fun child => decide (child ≤ {previous_count})"
        chunks = []
        for offset in range(0, len(rows), 64):
            chunk = f"{name}Part{offset // 64}"
            chunks.append(chunk)
            literal = ",\n".join("#[" + ",".join(map(str, row)) + "]" for row in rows[offset:offset + 64])
            print(f"\ndef {chunk} : Array Row := #[{literal}]")
            print(f"theorem {chunk}_checked : {chunk}.all (fun row => row.all ({predicate})) = true := by")
            print(f"  have reduced : {chunk}.toList.all (fun row => row.toList.all ({predicate})) = true := rfl")
            print("  simpa only [Array.all_toList] using reduced")
        body = " ++ ".join(chunks) or "#[]"
        print(f"\ndef {name} : Array Row := {body}")
        print(f"theorem {name}_size : {name}.size = {len(rows)} := by")
        if len(chunks) > 1:
            print(f"  simp only [{name}, Array.size_append]")
        print("  rfl")
        facts = [name, *(f"{chunk}_checked" for chunk in chunks)]
        if len(chunks) > 1:
            facts.extend(["Array.all_append", "Bool.true_and"])
        print(f"theorem {name}_checked : {name}.all (fun row => row.all ({predicate})) = true := by")
        if chunks:
            print(f"  simp only [{', '.join(facts)}]")
        else:
            print("  rfl")
        previous_count = len(rows)

    names = ",".join(f"layer{i}" for i in range(len(layers)))
    print(f"\ndef tables : Tables := #[{names}]")
    print(f"def root : Nat := {root}")
    print("\ntheorem checked : closedCheck tables = true := by")
    print("  unfold closedCheck\n  apply List.all_eq_true.mpr\n  intro layer _")
    print("  have inside : layer.val < 10 := layer.isLt")
    cases = " ∨ ".join(f"layer.val = {i}" for i in range(len(layers)))
    print(f"  have cases : {cases} := by omega")
    print("  rcases cases with " + " | ".join(["atLayer"] * len(layers)))
    for layer in range(len(layers)):
        print(f"  · have eq : layer = ⟨{layer}, by decide⟩ := Fin.ext atLayer\n    subst layer")
        if layer:
            print(f"    change layer{layer}.all (fun row => row.all (fun child => decide (child ≤ layer{layer - 1}.size))) = true")
            print(f"    rw [layer{layer - 1}_size]")
        print(f"    exact layer{layer}_checked")
    print("\ntheorem closed : tables.Closed digitWidth := closedCheck_sound tables checked")
    print("\nend A284516Certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    emit(*decode(args.certificate.read_bytes()))

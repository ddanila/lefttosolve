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


def emit_reset_membership(layers, root):
    # The exported reachable diagram has its reset path in the first
    # row of every layer. Other layouts still get the child-bound proof.
    if root != 1 or any(not rows or rows[0][int(layer == 0)] != 1
                        for layer, rows in enumerate(layers)):
        return

    print("""
private theorem child_of_first_row (tables : Tables) (layer field : Nat)
    (rows : Array Row) (row : Row)
    (layerRead : tables[layer]? = some rows) (rowRead : rows[0]? = some row) :
    tables.child layer 1 field = row[field]?.getD 0 := by
  simp [Tables.child, layerRead, rowRead]
""")
    path = "root"
    child_facts = []
    for layer in reversed(range(10)):
        field = int(layer == 0)
        name = f"layer{layer}"
        row = "#[" + ",".join(map(str, layers[layer][0])) + "]"
        fact = f"reset_child_{layer}"
        child_facts.append(fact)
        print(f"private theorem {fact} : tables.child {layer} 1 {field} = 1 := by")
        print(f"  have layerRead : tables[{layer}]? = some {name} := rfl")
        print(f"  have rowRead : {name}[0]? = some {row} := by")
        if len(layers[layer]) > 64:
            print(f"    have nonempty : 0 < {name}Part0.size := by decide")
            print(f"    unfold {name}")
            steps = (len(layers[layer]) - 1) // 64
            proof = "rfl"
            for _ in range(steps):
                proof = "(Array.getElem?_append_left (by (try simp only [Array.size_append]); omega)).trans (\n      " + proof + ")"
            print("    exact " + proof)
        else:
            print("    rfl")
        print(f"  exact (child_of_first_row tables {layer} {field} {name} {row} layerRead rowRead).trans rfl")
        path = f"tables.child {layer} ({path}) {field}"
    print("\ntheorem reset_member : tables.eval root (zeroFields 10) = true := by")
    print(f"  change ({path} == 1) = true")
    print("  rw [root, " + ", ".join(child_facts) + "]")
    print("  rfl")


PACKED_DECODER = """
private def decodeFields (base : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | width + 1, mask, code, prior =>
    if mask % 2 = 0 then
      prior.headD 0 :: decodeFields base width (mask / 2) code prior.tail
    else
      code % base :: decodeFields base width (mask / 2) (code / base) prior.tail

private def decodeChunk (width base : Nat) (codes : List Nat) : Array Row :=
  (codes.foldl (fun (prior, rows) packed =>
    let marker := 2 ^ width
    let mask := (packed / 2) % marker
    let code := packed / 2 / marker
    let row := decodeFields base width mask code (if packed % 2 = 0 then [] else prior)
    (row, rows.push row.toArray)) ([], #[])).2
"""


def pack_rows(rows, width, base):
    previous = (0,) * width
    result = []
    for row in rows:
        candidates = []
        for tag, reference in enumerate(((0,) * width, previous)):
            mask, code, factor = 0, 0, 1
            for index, (child, old_child) in enumerate(zip(row, reference)):
                if child != old_child:
                    mask |= 1 << index
                    code += child * factor
                    factor *= base
            candidates.append(tag + 2 * (mask + (code << width)))
        result.append(min(candidates))
        previous = row
    return result


BOUND_HELPERS = """
private def bounded (rows : Array Row) (bound : Nat) : Bool :=
  rows.all fun row => row.all fun child => decide (child ≤ bound)

private theorem bounded_of_list (rows : Array Row) (bound : Nat)
    (pass : rows.toList.all (fun row => row.toList.all (fun child => decide (child ≤ bound))) = true) :
    bounded rows bound = true := by
  simpa only [bounded, Array.all_toList] using pass

private theorem bounded_append (left right : Array Row) (bound : Nat) :
    bounded (left ++ right) bound = (bounded left bound && bounded right bound) := by
  simp only [bounded, Array.all_append]
"""


def emit(layers, root, *, packed=False):
    print("import DiagramPreimage\n\nnamespace A284516Certificate")
    print("open DiagramPreimage DiagramPreimage.Replay")
    if packed:
        print(PACKED_DECODER)
    print(BOUND_HELPERS)
    previous_count = 1
    for layer, rows in enumerate(layers):
        name = f"layer{layer}"
        chunks = []
        for offset in range(0, len(rows), 64):
            chunk = f"{name}Part{offset // 64}"
            chunks.append(chunk)
            section = rows[offset:offset + 64]
            if packed:
                width, base = 2 * layer + 3, previous_count + 1
                codes = ",".join(map(str, pack_rows(section, width, base)))
                print(f"\ndef {chunk} : Array Row := decodeChunk {width} {base} [{codes}]")
            else:
                literal = ",\n".join("#[" + ",".join(map(str, row)) + "]" for row in section)
                print(f"\ndef {chunk} : Array Row := #[{literal}]")
            print(f"theorem {chunk}_checked : bounded {chunk} {previous_count} = true :=")
            print("  bounded_of_list _ _ rfl")
        body = " ++ ".join(chunks) or "#[]"
        print(f"\ndef {name} : Array Row := {body}")
        print(f"theorem {name}_size : {name}.size = {len(rows)} := by")
        if len(chunks) > 1:
            print(f"  simp only [{name}, Array.size_append]")
        print("  rfl")
        facts = [name, *(f"{chunk}_checked" for chunk in chunks)]
        if len(chunks) > 1:
            facts.extend(["bounded_append", "Bool.true_and"])
        print(f"theorem {name}_checked : bounded {name} {previous_count} = true := by")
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
    emit_reset_membership(layers, root)
    print("\nend A284516Certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--packed", action="store_true")
    args = parser.parse_args()
    emit(*decode(args.certificate.read_bytes()), packed=args.packed)

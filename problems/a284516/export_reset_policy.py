"""Render the ascending A284516 reset policy as compressed Lean source."""

import argparse
from base64 import b64encode
from pathlib import Path

from pack_closure_indexes import pack_words


def varints(data):
    value = shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
    if shift:
        raise ValueError("truncated policy varint")


def emit(data, has_default=False):
    payload = pack_words(tuple(varints(data)))
    default = " (hasDefault := true)" if has_default else ""
    print(f'''import CertificateReset
import PackedClosureIndexes

namespace A284516ResetPolicy

def policy : Option CertificateReset.PolicyDiagram := do
  let tokens ← PackedClosureIndexes.decodePackedWords "{payload}"
  CertificateReset.decodePolicy tokens (smallestFirst := true){default}

end A284516ResetPolicy''')


def emit_chunks(data, has_default, chunk_rows):
    terminals, root, count, *rows = varints(data)
    if terminals != 11 or not 1 <= root <= terminals + count:
        raise ValueError("invalid policy header")
    print(f'''import CertificateReset
import PackedClosureIndexes

namespace A284516ResetPolicy
open CertificateReset

private def read (count : Nat) (payload : String) : Option (Array PolicyRow) := do
  let tokens ← PackedClosureIndexes.decodePackedWords payload
  decodePolicyRows {terminals + count} count tokens
''')
    offset = 0
    names = []
    for first in range(0, count, chunk_rows):
        size = min(chunk_rows, count - first)
        end = offset
        for _ in range(size):
            if end >= len(rows):
                raise ValueError("truncated policy row")
            end += 1 + (rows[end] // 16).bit_count()
        if end > len(rows):
            raise ValueError("truncated policy row")
        name = f"chunk{len(names)}"
        names.append(name)
        payload = pack_words(tuple(rows[offset:end]))
        print(f'def {name} (_ : Unit) := read {size} "{payload}"')
        offset = end
    if offset != len(rows):
        raise ValueError("unexpected policy tokens")
    flag = "true" if has_default else "false"
    print(f'''
def chunks : List (Unit → Option (Array PolicyRow)) := [{", ".join(names)}]

def policy : Option PolicyDiagram := do
  let rows ← chunks.foldlM (fun acc chunk => (chunk ()).map (acc ++ ·)) #[]
  return ⟨{root}, rows, true, {flag}⟩

end A284516ResetPolicy''')


def emit_bit_chunks(data, has_default, chunk_rows):
    terminals, root, count, *words = varints(data)
    if terminals != 11 or not 1 <= root <= terminals + count:
        raise ValueError("invalid policy header")
    layers = [[] for _ in range(10)]
    offset = 0
    for row in range(count):
        if offset == len(words):
            raise ValueError("truncated policy row")
        mask, digit = divmod(words[offset], 16)
        if digit >= 10 or not 0 < mask < 1 << (2 * digit + 3):
            raise ValueError("invalid policy row")
        end = offset + 1 + mask.bit_count()
        if end > len(words):
            raise ValueError("truncated policy children")
        children = words[offset + 1:end]
        layers[digit].append((terminals + 1 + row, mask, children))
        offset = end
    if offset != len(words):
        raise ValueError("unexpected policy tokens")

    refs = {ref: ref for ref in range(terminals + 1)}
    for layer in reversed(layers):
        for ref, _, _ in layer:
            refs[ref] = len(refs)

    print('''import CertificateReset
import PackedClosureIndexes

namespace A284516ResetPolicy
open CertificateReset DiagramPreimage

private def readChildren (base : Nat) : Nat → Nat → Nat → List Nat × Nat
  | 0, _, data => ([], data)
  | width + 1, mask, data =>
    let present := mask % 2 == 1
    let value := if present then data % base else 0
    let next := if present then data / base else data
    let (tail, rest) := readChildren base width (mask / 2) next
    (value :: tail, rest)

private def readRows (digit : Fin 10) (base : Nat) :
    Nat → Nat → Array PolicyRow → Array PolicyRow
  | 0, _, rows => rows
  | count + 1, data, rows =>
    let marker := 2 ^ digitWidth digit.val
    let (children, rest) := readChildren base (digitWidth digit.val) (data % marker) (data / marker)
    readRows digit base count rest (rows.push ⟨digit, children.toArray⟩)

private def readBlock (digit : Fin 10) (bits count : Nat) (payload : String) :
    Option (Array PolicyRow) := do
  let data ← PackedClosureIndexes.decodeLittleEndian payload
  return readRows digit (2 ^ bits) count data #[]
''')
    names = []
    bound = terminals
    for digit in reversed(range(10)):
        layer = layers[digit]
        width = 2 * digit + 3
        child_bits = bound.bit_length()
        for first in range(0, len(layer), chunk_rows):
            block = layer[first:first + chunk_rows]
            packed = used = 0
            for _, mask, children in block:
                packed |= mask << used
                used += width
                for child in children:
                    remapped = refs.get(child, 0)
                    if not 0 < remapped <= bound:
                        raise ValueError("policy child does not advance the field order")
                    packed |= remapped << used
                    used += child_bits
            payload = b64encode(packed.to_bytes((used + 7) // 8, "little")).decode("ascii")
            name = f"chunk{len(names)}"
            names.append(name)
            print(f'def {name} (_ : Unit) := readBlock {digit} {child_bits} {len(block)} "{payload}"')
        bound += len(layer)
    flag = "true" if has_default else "false"
    print(f'''
def chunks : List (Unit → Option (Array PolicyRow)) := [{", ".join(names)}]

def policy : Option PolicyDiagram := do
  let rows ← chunks.foldlM (fun acc chunk => (chunk ()).map (acc ++ ·)) #[]
  return ⟨{refs[root]}, rows, true, {flag}⟩

end A284516ResetPolicy''')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="output of an ascending policy export")
    parser.add_argument("--with-default", action="store_true",
                        help="read output from --export-reset-policy-overrides")
    parser.add_argument("--chunk-rows", type=int, help="encode independently loadable blocks of rows")
    args = parser.parse_args()
    data = args.certificate.read_bytes()
    if args.chunk_rows is None:
        emit(data, args.with_default)
    elif args.chunk_rows < 1:
        parser.error("--chunk-rows must be positive")
    else:
        emit_chunks(data, args.with_default, args.chunk_rows)

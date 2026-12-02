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


def policy_layers(data):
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

    return terminals, root, layers


def emit_bit_chunks(data, has_default, chunk_rows):
    terminals, root, layers = policy_layers(data)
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
    emit_policy_root(names, refs[root], has_default)


def emit_policy_root(names, root, has_default):
    flag = "true" if has_default else "false"
    print(f'''
def chunks : List (Unit → Option (Array PolicyRow)) := [{", ".join(names)}]

def policy : Option PolicyDiagram := do
  let rows ← chunks.foldlM (fun acc chunk => (chunk ()).map (acc ++ ·)) #[]
  return ⟨{root}, rows, true, {flag}⟩

end A284516ResetPolicy''')


def encode_delta(value, previous, bits):
    # Low bits select unchanged, zero, a fixed-width value, or a signed
    # Elias gamma offset. Use the offset only when it costs fewer bits.
    if value == previous:
        return 0, 1
    if value == 0:
        return 1, 2
    delta = value - previous
    offset = 2 * delta if delta >= 0 else -2 * delta - 1
    exponent = offset.bit_length() - 1
    if 2 * exponent + 1 >= bits:
        return 3 | (value << 3), 3 + bits
    gamma = (1 << exponent) | ((offset - (1 << exponent)) << (exponent + 1))
    return 7 | (gamma << 3), 4 + 2 * exponent


def remap_policy_row(refs, width, mask, children):
    if 0 in children:
        raise ValueError("explicit policy children must be positive")
    values = iter(children)
    try:
        return tuple(refs[next(values)] if mask >> field & 1 else 0
                     for field in range(width))
    except KeyError as error:
        raise ValueError("policy child does not advance the field order") from error


def emit_delta_chunks(data, has_default, chunk_rows, *, indexed=False):
    terminals, root, layers = policy_layers(data)
    refs = {ref: ref for ref in range(terminals + 1)}
    print('''import CertificateReset

namespace A284516ResetPolicy
open CertificateReset DiagramPreimage

private def readGamma : Nat → Nat → Nat → Nat × Nat
  | 0, _, data => (1, data)
  | fuel + 1, scale, data =>
    if data % 2 = 1 then
      (scale + data / 2 % scale, data / (2 * scale))
    else readGamma fuel (2 * scale) (data / 2)

private def readChildren (base bits : Nat) :
    Nat → Nat → List Nat → List Nat × Nat
  | 0, data, _ => ([], data)
  | width + 1, data, prior =>
    let previous := prior.headD 0
    let (value, rest) :=
      if data % 2 = 0 then (previous, data / 2)
      else if data % 4 = 1 then (0, data / 4)
      else if data % 8 = 3 then (data / 8 % base, data / (8 * base))
      else
        let (offset, tail) := readGamma (bits + 1) 1 (data / 8)
        (if offset % 2 = 0 then previous + offset / 2 else previous - (offset + 1) / 2, tail)
    let (children, tail) := readChildren base bits width rest prior.tail
    (value :: children, tail)
''')
    if indexed:
        print('''private def readRowAt (digit : Fin 10) (base bits : Nat)
    (index data : Nat) (prior : List Nat) : PolicyRow :=
  let (children, rest) := readChildren base bits (digitWidth digit.val) data prior
  match index with
  | 0 => ⟨digit, children.toArray⟩
  | next + 1 => readRowAt digit base bits next rest children
''')
    else:
        print('''
private def readRows (digit : Fin 10) (base bits : Nat) :
    Nat → Nat → List Nat → Array PolicyRow → Array PolicyRow
  | 0, _, _, rows => rows
  | count + 1, data, prior, rows =>
    let (children, rest) := readChildren base bits (digitWidth digit.val) data prior
    readRows digit base bits count rest children (rows.push ⟨digit, children.toArray⟩)

private def readBlock (digit : Fin 10) (bits count data : Nat) :
    Option (Array PolicyRow) :=
  some (readRows digit (2 ^ bits) bits count data [] #[])
''')
    names = []
    for digit in reversed(range(10)):
        width = 2 * digit + 3
        bits = (len(refs) - 1).bit_length()
        rows = sorted((remap_policy_row(refs, width, mask, children), ref)
                      for ref, mask, children in layers[digit])
        packets = []
        for first in range(0, len(rows), chunk_rows):
            block = rows[first:first + chunk_rows]
            packed = used = 0
            prior = (0,) * width
            for row, ref in block:
                refs[ref] = len(refs)
                for value, previous in zip(row, prior):
                    token, length = encode_delta(value, previous, bits)
                    packed |= token << used
                    used += length
                prior = row
            if indexed:
                packets.append(f"{packed:#x}")
            else:
                name = f"chunk{len(names)}"
                names.append(name)
                print(f"def {name} (_ : Unit) := readBlock {digit} {bits} {len(block)} {packed:#x}")
        if indexed and packets:
            groups = [f"(fun _ => #[{', '.join(packets[start:start + 16])}])"
                      for start in range(0, len(packets), 16)]
            names.append(f"⟨{digit}, {bits}, {len(rows)}, #[{', '.join(groups)}]⟩")
    if indexed:
        emit_indexed_root(names, refs[root], has_default, chunk_rows)
    else:
        emit_policy_root(names, refs[root], has_default)


def emit_indexed_root(layers, root, has_default, chunk_rows):
    flag = "true" if has_default else "false"
    print(f'''private structure IndexedLayer where
  digit : Fin 10
  bits : Nat
  count : Nat
  packets : Array (Unit → Array Nat)

private def readLayer : List IndexedLayer → Nat → Option PolicyRow
  | [], _ => none
  | layer :: rest, index =>
    if index < layer.count then
      let packet := index / {chunk_rows}
      let group := layer.packets[packet / 16]?.getD (fun _ => #[])
      let data := (group ())[packet % 16]?.getD 0
      some (readRowAt layer.digit (2 ^ layer.bits) layer.bits (index % {chunk_rows}) data [])
    else readLayer rest (index - layer.count)

private def layers : List IndexedLayer := [{", ".join(layers)}]

def readRow (index : Nat) : Option PolicyRow := readLayer layers index

def root : Nat := {root}

def choose : DiagramPreimage.Replay.Context → Option (Fin 10) :=
  chooseIndexed readRow root {flag}

end A284516ResetPolicy''')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="output of an ascending policy export")
    parser.add_argument("--with-default", action="store_true",
                        help="read output from --export-reset-policy-overrides")
    blocks = parser.add_mutually_exclusive_group()
    blocks.add_argument("--chunk-rows", type=int, help="encode independently loadable blocks of rows")
    blocks.add_argument("--delta-rows", type=int, help="encode blocks as numeric row differences")
    blocks.add_argument("--indexed-rows", type=int, help="encode numeric blocks with direct row lookup")
    args = parser.parse_args()
    data = args.certificate.read_bytes()
    delta_rows = args.delta_rows if args.indexed_rows is None else args.indexed_rows
    if delta_rows is not None:
        if delta_rows < 1:
            parser.error("--delta-rows and --indexed-rows must be positive")
        emit_delta_chunks(data, args.with_default, delta_rows, indexed=args.indexed_rows is not None)
    elif args.chunk_rows is None:
        emit(data, args.with_default)
    elif args.chunk_rows < 1:
        parser.error("--chunk-rows must be positive")
    else:
        emit_chunks(data, args.with_default, args.chunk_rows)

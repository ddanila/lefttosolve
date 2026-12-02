"""Render the ascending A284516 reset policy as compressed Lean source."""

import argparse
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

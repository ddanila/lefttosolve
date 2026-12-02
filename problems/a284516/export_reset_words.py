"""Render a binary A284516 reset-word certificate as Lean source."""

import argparse
from base64 import b64encode
from pathlib import Path


def blocks(payload, block_tokens):
    current = []
    checkpoint = []
    start = count = value = shift = 0
    for end, byte in enumerate(payload, 1):
        value += (byte & 127) << shift
        if byte >= 128:
            shift += 7
            continue
        pops, code = divmod(value, 20)
        if pops > len(current):
            raise ValueError("reset-word token pops beyond its checkpoint")
        current = [code // 2, *current[pops:]]
        if len(current) > 25:
            raise ValueError("reset word exceeds 25 digits")
        count += 1
        value = shift = 0
        if count == block_tokens:
            yield checkpoint, payload[start:end]
            checkpoint = current
            start, count = end, 0
    if shift:
        raise ValueError("truncated reset-word token")
    if count:
        yield checkpoint, payload[start:]


def emit_blocks(data, flag, block_tokens):
    chunks = ",\n".join(
        "fun _=> read [" + ",".join(map(str, checkpoint)) + '] "' +
        b64encode(payload).decode("ascii") + '"'
        for checkpoint, payload in blocks(data, block_tokens)
    )
    print(f'''private def read (checkpoint : List (Fin 10)) (payload : String) :
    Option (List (List (Fin 10))) := do
  let tokens ← PackedClosureIndexes.decodeVarints payload
  ResetBoxes.decodeSuffixChunk checkpoint tokens

def chunks : List (Unit → Option (List (List (Fin 10)))) := [{chunks}]

def words : Option (List (List (Fin 10))) := do
  let decoded ← chunks.mapM fun block => block ()
  let retained := decoded.flatten
  return if {flag} then [] :: retained else retained''')


def emit(data, block_tokens=None):
    if not data or data[0] not in (0, 1):
        raise ValueError("invalid reset-word header")

    flag = "true" if data[0] else "false"
    print("import PackedClosureIndexes\nimport ResetBoxes\n\nnamespace A284516ResetWords\n")
    if block_tokens:
        emit_blocks(data[1:], flag, block_tokens)
    else:
        payload = b64encode(data[1:]).decode("ascii")
        print(f'''def payload : String := "{payload}"

def words : Option (List (List (Fin 10))) := do
  let tokens ← PackedClosureIndexes.decodeVarints payload
  ResetBoxes.decodeSuffixTree {flag} tokens''')
    print("\nend A284516ResetWords")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--chunk-tokens", type=int)
    args = parser.parse_args()
    if args.chunk_tokens is not None and args.chunk_tokens < 1:
        parser.error("--chunk-tokens must be positive")
    emit(args.certificate.read_bytes(), args.chunk_tokens)

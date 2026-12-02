"""Render a binary A284516 reset-word or merge certificate as Lean source."""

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


def emit_merges(data, first_index, block_steps):
    """Split only after a complete triple and label each block with its starting index."""
    print("import PackedClosureIndexes\nimport ResetBoxes\n\nnamespace A284516ResetMerges\n")
    print('''private def read (next : Nat) (payload : String) : Option (List ResetBoxes.MergeStep) := do
  let tokens ← PackedClosureIndexes.decodeVarints payload
  ResetBoxes.decodeMergeSteps next tokens
''')
    names = []

    def emit_chunk(payload):
        name = f"chunk{len(names)}"
        names.append(name)
        encoded = b64encode(payload).decode("ascii")
        print(f'def {name} (_ : Unit) := read {first_index} "{encoded}"')

    start = count = 0
    for end, byte in enumerate(data, 1):
        if byte >= 128:
            continue
        count += 1
        if count == 3 * block_steps:
            emit_chunk(data[start:end])
            start = end
            first_index += block_steps
            count = 0
    if count % 3 or (data and data[-1] >= 128):
        raise ValueError("truncated reset merge triple")
    if start < len(data):
        emit_chunk(data[start:])
    print("\ndef chunks : Array (Unit → Option (List ResetBoxes.MergeStep)) := #[")
    print(",\n".join(names))
    print("]\n\nend A284516ResetMerges")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--chunk-tokens", type=int, help="word tokens or whole merge triples per chunk")
    parser.add_argument("--merge-start", type=int, help="first merge index for a merge trace")
    args = parser.parse_args()
    if args.chunk_tokens is not None and args.chunk_tokens < 1:
        parser.error("--chunk-tokens must be positive")
    data = args.certificate.read_bytes()
    if args.merge_start is None:
        emit(data, args.chunk_tokens)
    elif args.merge_start < 0:
        parser.error("--merge-start must be nonnegative")
    else:
        emit_merges(data, args.merge_start, args.chunk_tokens or 128)

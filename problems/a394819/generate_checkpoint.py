"""Emit a sorted Faro table for validation by the Lean checkpoint proofs."""

import argparse
import json
from itertools import pairwise

from check import patterns


def encode_chunk(words):
    records = []
    for previous, word in pairwise([b"", *words]):
        shared = next(
            (i for i, (a, b) in enumerate(zip(previous, word)) if a != b),
            len(previous),
        )
        suffix = word[shared:]
        if len(suffix) % 2:
            suffix += b"\0"
        pairs = "".join(chr(33 + a * 8 + b) for a, b in zip(suffix[::2], suffix[1::2]))
        records.append(chr(33 + shared) + pairs)
    return json.dumps("|".join(records))


def emit_checkpoint(width, blocks, chunk_size):
    print("import FaroCertificate")
    print("open A394819")
    print(f"namespace FaroCheckpoint{width}")
    rows = ["[]"]
    for block_count in range(1, blocks + 1):
        words = sorted(patterns(block_count, width))
        chunks = []
        for start in range(0, len(words), chunk_size):
            name = f"row{block_count}Chunk{start // chunk_size}"
            encoded = encode_chunk(words[start : start + chunk_size])
            print(f"def {name} := decodeFaroChunk {block_count * width} {encoded}")
            chunks.append(name)
        row = f"row{block_count}"
        print(f"def {row} := List.flatten [{', '.join(chunks)}]")
        rows.append(row)
    print(f"def checkpoint : Array (List (List Nat)) := #[{', '.join(rows)}]")
    print(f"end FaroCheckpoint{width}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("blocks", type=int, choices=range(1, 9))
    parser.add_argument("--chunk-size", type=int, default=64)
    args = parser.parse_args()
    if args.width < 1 or args.width * args.blocks > 91 or args.chunk_size < 1:
        parser.error("require positive arguments and a word length of at most 91")
    emit_checkpoint(args.width, args.blocks, args.chunk_size)

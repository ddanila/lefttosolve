"""Emit a sorted Faro table for validation by the Lean checkpoint proofs."""

import argparse
from itertools import pairwise

from check import patterns


def encode_chunk(words):
    payload = 0
    offset = 0
    for previous, word in pairwise([b"", *words]):
        shared = next(
            (i for i, (a, b) in enumerate(zip(previous, word)) if a != b),
            len(previous),
        )
        payload |= shared << offset
        offset += 6
        prediction = previous or bytes(len(word))
        for label, prior in zip(word[shared:], prediction[shared:]):
            if label == prior:
                offset += 1
            else:
                payload |= (2 * label + 1) << offset
                offset += 4
    return f"{payload:#x}"


def emit_checkpoint(width, blocks, chunk_size, packed=False):
    module = "FaroPackedCheckpoint" if packed else "FaroCertificate"
    decoder = "decodePackedKeyChunk" if packed else "decodeFaroChunk"
    word_type = "Nat" if packed else "List Nat"
    print(f"import {module}")
    print("open A394819")
    print(f"namespace FaroCheckpoint{width}")
    rows = ["[]"]
    for block_count in range(1, blocks + 1):
        words = sorted(patterns(block_count, width))
        chunks = []
        for start in range(0, len(words), chunk_size):
            name = f"row{block_count}Chunk{start // chunk_size}"
            chunk = words[start : start + chunk_size]
            encoded = encode_chunk(chunk)
            print(f"def {name} := {decoder} {block_count * width} {len(chunk)} {encoded}")
            chunks.append(name)
        rows.append(f"[{', '.join(chunks)}]")
    print(f"def chunks : Array (List (List ({word_type}))) := #[{', '.join(rows)}]")
    print("def checkpoint := chunks.map List.flatten")
    print(f"end FaroCheckpoint{width}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("blocks", type=int, choices=range(1, 9))
    parser.add_argument("--chunk-size", type=int, default=64)
    parser.add_argument("--packed", action="store_true")
    args = parser.parse_args()
    if args.width < 1 or args.width * args.blocks > 64 or args.chunk_size < 1:
        parser.error("require positive arguments and a word length of at most 64")
    emit_checkpoint(args.width, args.blocks, args.chunk_size, args.packed)

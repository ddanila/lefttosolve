"""Generate compressed A284516 closure indexes from the reachable-state diagram."""

import argparse
from base64 import b64encode
from collections import defaultdict
import json
from pathlib import Path

from export_lean_tables import decode


def digit_move(layer, field, chosen):
    radius = layer + 1
    age = field - radius if field > radius else field
    if layer == chosen:
        return radius + 1 if age == 0 else 1 if age == radius else None
    if field == 2 * radius:
        return None
    return field + 1 if 0 < age < radius else 0


def closure_indexes(layers, root):
    indexed = []
    for chosen in range(len(layers)):
        pairs = {(root, root)}
        for layer in reversed(range(len(layers) + 1)):
            slots = [[] for _ in range(max((source for source, _ in pairs), default=-1) + 1)]
            for source, target in sorted(pairs):
                slots[source].append(target)
            indexed.append(tuple(map(tuple, slots)))
            if layer == 0:
                if not all(source != 1 or target == 1 for source, target in pairs):
                    raise ValueError(f"closure fails for digit {chosen}")
                break
            rows = layers[layer - 1]
            following = set()
            for source, target in pairs:
                for field, child in enumerate(rows[source - 1]):
                    output = digit_move(layer - 1, field, chosen)
                    if child and output is not None:
                        following.add((child, rows[target - 1][output] if target else 0))
            pairs = following
    return indexed


def put_varint(output, value):
    while value >= 128:
        output.append(128 + value % 128)
        value //= 128
    output.append(value)


def pack_words(words):
    """Emit literals as word + 2, and copies as 1, length, distance."""
    width = 4
    matches = defaultdict(list)
    output = bytearray()
    position = 0
    while position < len(words):
        key = words[position:position + width]
        length = 0
        distance = 0
        for start in reversed(matches[key][-24:]):
            limit = min(len(words) - position, 4096)
            found = width
            while found < limit and words[start + found] == words[position + found]:
                found += 1
            if found > length:
                length = found
                distance = position - start
        if length >= width:
            for word in (1, length, distance):
                put_varint(output, word)
        else:
            length = 1
            put_varint(output, words[position] + 2)
        for start in range(position, min(position + length, len(words) - width + 1)):
            matches[words[start:start + width]].append(start)
        position += length
    return b64encode(output).decode("ascii")


def pack_indexes(indexes, block_slots=None):
    distinct = sorted(set(indexes))
    ref = {index: number for number, index in enumerate(distinct)}
    lengths = [len(index) for index in distinct]
    if block_slots is None:
        words = tuple(word for index in distinct for row in index for word in (len(row), *row))
        blocks = pack_words(words)
    else:
        blocks = [
            [pack_words(tuple(word for row in index[offset:offset + block_slots]
                              for word in (len(row), *row)))
             for offset in range(0, len(index), block_slots)]
            for index in distinct
        ]
    return {"lengths": lengths, "index_ids": [ref[index] for index in indexes],
            "block_slots": block_slots, "blocks": blocks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--block-slots", type=int)
    args = parser.parse_args()
    if args.block_slots is not None and args.block_slots < 1:
        parser.error("--block-slots must be positive")
    layers, root = decode(args.certificate.read_bytes())
    print(json.dumps(pack_indexes(closure_indexes(layers, root), args.block_slots),
                     separators=(",", ":")))

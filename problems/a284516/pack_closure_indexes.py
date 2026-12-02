"""Generate compressed A284516 closure indexes from the reachable-state diagram."""

import argparse
from base64 import b64decode, b64encode
from collections import Counter, defaultdict
import heapq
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


def numeric_slots(index):
    """Pack each source slot for IndexedClosure.PairSlots."""
    bits = max(1, max((target + 1 for row in index for target in row), default=0).bit_length())
    packets = []
    for row in index:
        if len(row) > 16:
            raise ValueError("the numeric slot decoder reads at most 16 targets")
        packets.append(sum((target + 1) << (bits * i) for i, target in enumerate(row)))
    return {"bits": bits, "packets": packets}


def pack_slot_dictionaries(indexes):
    """Share target words between indexes with the same target width."""
    groups = defaultdict(list)
    for index, identifier in indexes.items():
        data = numeric_slots(index)
        groups[data["bits"]].append((identifier, data["packets"]))
    dictionaries = {}
    references = {}
    for bits, entries in groups.items():
        counts = Counter(word for _, words in entries for word in words)
        ranked = [word for word, _ in counts.most_common()]
        # Reorder within each code width to keep neighboring words similar in size.
        ordered = ranked[:1] + sorted(ranked[1:256], key=int.bit_length)
        ordered += sorted(ranked[256:], key=int.bit_length)
        ids = {word: i for i, word in enumerate(ordered)}
        ref_bits = max(1, (len(ordered) - 1).bit_length())
        short_bits = min(ref_bits, 8)
        blocks = []
        for start in range(0, len(ordered), 16):
            block = ordered[start:start + 16]
            width = max(1, max(block).bit_length())
            blocks.append((width, sum(word << (i * width) for i, word in enumerate(block))))
        dictionaries[bits] = blocks
        for identifier, words in entries:
            packets = []
            for start in range(0, len(words), 32):
                short = []
                long = []
                short_mask = long_mask = 0
                for position, word in enumerate(words[start:start + 32]):
                    ref = ids[word]
                    if not ref:
                        continue
                    if ref < 1 << short_bits:
                        short_mask |= 1 << position
                        short.append(ref)
                    else:
                        long_mask |= 1 << position
                        long.append(ref)
                packed = short_mask | (long_mask << 32) | (len(short) << 64)
                packed |= sum(ref << (70 + i * short_bits) for i, ref in enumerate(short))
                long_start = 70 + len(short) * short_bits
                packed |= sum(ref << (long_start + i * ref_bits) for i, ref in enumerate(long))
                packets.append(packed)
            references[identifier] = (bits, len(words), ref_bits, packets)
    return dictionaries, references


def put_varint(output, value):
    while value >= 128:
        output.append(128 + value % 128)
        value //= 128
    output.append(value)


def packed_operations(words):
    """Yield literals as word + 2, and copies as 1, length, distance."""
    width = 4
    matches = defaultdict(list)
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
            yield (1, length, distance)
        else:
            length = 1
            yield (words[position] + 2,)
        for start in range(position, min(position + length, len(words) - width + 1)):
            matches[words[start:start + width]].append(start)
        position += length


def pack_word_blocks(words, block_ops=None):
    """Split at instruction boundaries while retaining the original back-references."""
    blocks = []
    output = bytearray()
    for i, operation in enumerate(packed_operations(words), 1):
        for value in operation:
            put_varint(output, value)
        if block_ops is not None and i % block_ops == 0:
            blocks.append(b64encode(output).decode("ascii"))
            output.clear()
    if output or not blocks:
        blocks.append(b64encode(output).decode("ascii"))
    return blocks


def pack_words(words):
    return pack_word_blocks(words)[0]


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


def prefix_tree_bits(tree):
    if isinstance(tree, int):
        return tree << 1, 9
    left, left_width = prefix_tree_bits(tree[0])
    right, right_width = prefix_tree_bits(tree[1])
    return 1 | (left << 1) | (right << (1 + left_width)), 1 + left_width + right_width


def prefix_pack(index_data, chunk_bytes=128):
    """Prefix-code byte chunks with one shared tree, retaining the index framing."""
    blocks = index_data["blocks"]
    streams = ([blocks] if isinstance(blocks, str)
               else [stream for index in blocks for stream in index])
    raw = [b64decode(stream) for stream in streams]
    tree, streams_encoded = prefix_encode(raw, chunk_bytes)
    packed = iter(streams_encoded)
    encoded = next(packed) if isinstance(blocks, str) else [[next(packed) for _ in row] for row in blocks]
    return {**index_data, "tree": tree, "tree_bits": hex(prefix_tree_bits(tree)[0]),
            "blocks": encoded}


def prefix_encode(raw, chunk_bytes):
    frequencies = Counter(byte for stream in raw for byte in stream)
    queue = [(count, order, byte) for order, (byte, count) in enumerate(sorted(frequencies.items()))]
    heapq.heapify(queue)
    order = len(queue)
    while len(queue) > 1:
        left_count, _, left = heapq.heappop(queue)
        right_count, _, right = heapq.heappop(queue)
        heapq.heappush(queue, (left_count + right_count, order, [left, right]))
        order += 1
    tree = queue[0][2] if queue else 0
    codes = {}

    def visit(node, code=0, width=0):
        if isinstance(node, int):
            codes[node] = code, width
        else:
            visit(node[0], code, width + 1)
            visit(node[1], code | (1 << width), width + 1)

    visit(tree)

    def pack_chunks(stream):
        result = []
        for start in range(0, len(stream), chunk_bytes):
            chunk = stream[start:start + chunk_bytes]
            packed, offset = 0, 0
            for byte in chunk:
                code, width = codes[byte]
                packed |= code << offset
                offset += width
            result.append([len(chunk), hex(packed)])
        return result

    return tree, list(map(pack_chunks, raw))


def pack_dictionary(indexes, block_slots):
    distinct = sorted(set(indexes))
    ref = {index: number for number, index in enumerate(distinct)}
    frequency = Counter(row for index in distinct for row in index)
    dictionary = sorted((row for row, count in frequency.items() if count > 1),
                        key=lambda row: (-frequency[row], row))
    row_ids = {row: number + 1 for number, row in enumerate(dictionary)}

    def put_row(output, row):
        put_varint(output, len(row))
        previous = 0
        for target in row:
            put_varint(output, target - previous)
            previous = target

    dictionary_bytes = []
    for offset in range(0, len(dictionary), block_slots):
        output = bytearray()
        for row in dictionary[offset:offset + block_slots]:
            put_row(output, row)
        dictionary_bytes.append(output)

    index_bytes = []
    for index in distinct:
        blocks = []
        for offset in range(0, len(index), block_slots):
            output = bytearray()
            for row in index[offset:offset + block_slots]:
                token = row_ids.get(row, 0)
                put_varint(output, token)
                if token == 0:
                    put_row(output, row)
            blocks.append(output)
        index_bytes.append(blocks)

    tree, streams = prefix_encode(dictionary_bytes + [b for blocks in index_bytes for b in blocks], 128)
    encoded = iter(streams)
    return {
        "lengths": [len(index) for index in distinct],
        "index_ids": [ref[index] for index in indexes],
        "block_slots": block_slots,
        "tree_bits": hex(prefix_tree_bits(tree)[0]),
        "dictionary_size": len(dictionary),
        "dictionary": [next(encoded) for _ in dictionary_bytes],
        "blocks": [[next(encoded) for _ in index] for index in index_bytes],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--block-slots", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prefix", action="store_true")
    mode.add_argument("--dictionary", action="store_true")
    mode.add_argument("--numeric-slots", action="store_true")
    args = parser.parse_args()
    if args.block_slots is not None and args.block_slots < 1:
        parser.error("--block-slots must be positive")
    layers, root = decode(args.certificate.read_bytes())
    indexes = closure_indexes(layers, root)
    if args.numeric_slots:
        data = [numeric_slots(index) for index in indexes]
    elif args.dictionary:
        data = pack_dictionary(indexes, args.block_slots or 64)
    else:
        data = pack_indexes(indexes, args.block_slots)
        if args.prefix:
            data = prefix_pack(data)
    print(json.dumps(data, separators=(",", ":")))

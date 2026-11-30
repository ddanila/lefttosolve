"""Compress pairs of canonical words using shared, position-specific fragments."""

from functools import cache
from itertools import groupby

from generate_rectangle_checkpoint import pack


BASE64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"


def base64_nat(value):
    digits = []
    while value:
        digits.append(BASE64[value & 63])
        value >>= 6
    return "".join(digits)


def interleaved_words(buckets):
    example = next(pair for bucket in buckets for pair in bucket)
    lengths = tuple(map(len, example))
    order = sorted(
        ((side, i) for side, length in enumerate(lengths) for i in range(length)),
        key=lambda pos: pos[1] * lengths[1 - pos[0]],
    )
    words = [[bytes(pair[side][i] for side, i in order) for pair in bucket] for bucket in buckets]
    return order, words


def dictionary_layout(words):
    """Choose column lengths by minimizing the estimated source size."""
    length = len(words[0])

    @cache
    def best(start):
        if start == length:
            return 0, ()
        choices = []
        for end in range(start + 1, min(start + 16, length) + 1):
            size = len({word[start:end] for word in words})
            index_bits = (size - 1).bit_length()
            # Row indices use base64 and fragment dictionaries use hex.
            cost = len(words) * index_bits * 2 + (end - start) * size * 12
            rest_cost, rest = best(end)
            choices.append((cost + rest_cost, (end,) + rest))
        return min(choices)

    return best(0)[1]


def emit_dictionary_row(n, buckets):
    order, words = interleaved_words(buckets)
    flat = [word for bucket in words for word in bucket]
    columns = []
    metadata = []
    start = 0
    for end in dictionary_layout(flat):
        fragments = sorted({word[start:end] for word in flat})
        index_bits = (len(fragments) - 1).bit_length()
        left_positions = [i for i, (side, _) in enumerate(order[start:end]) if side == 0]
        right_positions = [i for i, (side, _) in enumerate(order[start:end]) if side == 1]
        packed = [pack(bytes(fragment[i] for i in left_positions + right_positions))
                  for fragment in fragments]
        entry_blocks = []
        for index in range(0, len(packed), 64):
            entries = sum(part << (4 * (end - start) * slot)
                          for slot, part in enumerate(packed[index:index+64]))
            entry_blocks.append(f"{entries:#x}")
        columns.append(
            f'⟨{len(left_positions)}, {len(right_positions)}, {index_bits}, '
            f'#[{", ".join(entry_blocks)}]⟩'
        )
        metadata.append((start, end, index_bits, {part: i for i, part in enumerate(fragments)}))
        start = end

    print(f"private def dictionary{n} : List PairDictionaryColumn := [")
    print("  " + ",\n  ".join(columns) + "]")
    specs = []
    for bucket in words:
        blocks = []
        for index in range(0, len(bucket), 2):
            payload, offset = 0, 0
            for word in bucket[index:index+2]:
                for start, end, bits, indices in metadata:
                    payload |= indices[word[start:end]] << offset
                    offset += bits
            blocks.append(f'"{base64_nat(payload)}"')
        specs.append((len(bucket), "[" + ", ".join(blocks) + "]"))
    print(f"private def buckets{n} : Array (List PackedPair) :=")
    print("  (([")
    runs = []
    for empty, group in groupby(specs, key=lambda spec: spec[0] == 0):
        members = list(group)
        if empty:
            runs.append(f'List.replicate {len(members)} (0, [])')
        else:
            runs.append("[" + ", ".join(f"({count}, {data})" for count, data in members) + "]")
    print("    " + ",\n    ".join(runs) + "] : List (List (Nat × List String))).flatten.toArray).map fun spec =>")
    print(f"    decodePairDictionaryBlocks dictionary{n} spec.1 spec.2")

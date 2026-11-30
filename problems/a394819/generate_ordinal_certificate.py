"""Generate packed representatives and duplicate witnesses for a Faro row."""

import argparse

from check import canonical, faro, patterns


def ordinal_certificate(blocks, width):
    """Use the row order and join order expected by packedJoinAtOrdinal."""
    rows = [[], *[sorted(patterns(n, width)) for n in range(1, blocks)]]
    representatives = {}
    duplicates = []
    ordinal = 0
    for left_size in range(1, blocks):
        right_size = blocks - left_size
        shift = bytes((label + left_size) % 256 for label in range(256))
        shifted_rights = [word.translate(shift) for word in rows[right_size]]
        can_shuffle = left_size % right_size == 0 or right_size % left_size == 0
        for left in rows[left_size]:
            for right in shifted_rights:
                keys = [left + right]
                if can_shuffle:
                    keys.append(canonical(faro(left, right), blocks))
                for key in keys:
                    representative = representatives.setdefault(key, ordinal)
                    if representative != ordinal:
                        duplicates.append((ordinal, representative))
                    ordinal += 1
    return ordinal, [representatives[key] for key in sorted(representatives)], duplicates


def encode_deltas(ordinals, previous=0):
    """Pack the first differences consumed by decodeOrdinalDeltas."""
    payload = 0
    offset = 0
    for ordinal in ordinals:
        difference = ordinal - previous
        previous = ordinal
        if difference in (1, 2, 12):
            code, size = {2: (0, 1), 1: (1, 2), 12: (3, 3)}[difference]
        else:
            signed = 2 * difference if difference >= 0 else -2 * difference - 1
            if signed >= 1 << 17:
                raise ValueError("ordinal difference does not fit the signed field")
            code, size = (signed << 3) | 7, 20
        payload |= code << offset
        offset += size
    return payload


def encode_pairs(pairs, bits):
    """Store the source ordinal first, followed by the representative ordinal."""
    return sum(
        (source | (target << bits)) << (2 * bits * index)
        for index, (source, target) in enumerate(pairs)
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=int, choices=range(2, 10))
    parser.add_argument("width", type=int)
    args = parser.parse_args()
    if args.width < 1:
        parser.error("width must be positive")
    count, representatives, duplicates = ordinal_certificate(args.blocks, args.width)
    bits = (count - 1).bit_length()
    print(f"def joinCount : Nat := {count}")
    print(f"def representatives := decodeOrdinalDeltas {len(representatives)} 0 {encode_deltas(representatives):#x}")
    print(f"def duplicateCodes := decodeOrdinalFields {2 * bits} {len(duplicates)} {encode_pairs(duplicates, bits):#x}")
    print(f"def duplicates := duplicateCodes.map fun code => (code % (2^{bits}), code >>> {bits})")

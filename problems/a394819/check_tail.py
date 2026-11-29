"""Check every block size for a fixed number of blocks using affine position maps."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from math import factorial

from check import patterns


@cache
def trees(blocks):
    if blocks == 1:
        return (None,)
    return tuple(
        (shuffle, left_size, left, right)
        for left_size in range(1, blocks)
        for left in trees(left_size)
        for right in trees(blocks - left_size)
        for shuffle in (False, True)
        if not shuffle or max(left_size, blocks - left_size) % min(left_size, blocks - left_size) == 0
    )


def evaluate(tree, labels, size):
    if tree is None:
        return labels * size
    shuffle, split, left_tree, right_tree = tree
    left = evaluate(left_tree, labels[:split], size)
    right = evaluate(right_tree, labels[split:], size)
    if not shuffle:
        return left + right
    if len(left) <= len(right):
        ratio = len(right) // len(left)
        return b"".join(left[i:i + 1] + right[ratio * i:ratio * (i + 1)] for i in range(len(left)))
    ratio = len(left) // len(right)
    return b"".join(left[ratio * i:ratio * (i + 1)] + right[i:i + 1] for i in range(len(right)))


def positions(tree, labels, size):
    rows = [[] for _ in labels]
    for position, label in enumerate(evaluate(tree, labels, size)):
        rows[label].append(position)
    return rows


def exceptional_quotient(left, right):
    """Return the only possible meeting point of two distinct signatures."""
    left_rates, left_bases = left
    right_rates, right_bases = right
    offset = None
    for a, b, x, y in zip(left_rates, right_rates, left_bases, right_bases):
        if a == b:
            if x != y:
                return None
            continue
        candidate, remainder = divmod(y - x, a - b)
        if remainder or candidate < 0 or (offset is not None and offset != candidate):
            return None
        offset = candidate
    return None if offset is None else offset + 2


def tail_signatures(blocks, period, residue):
    groups = defaultdict(set)
    labels = tuple(bytes(p) for p in permutations(range(blocks)))
    for tree in trees(blocks):
        for labeling in labels:
            low = positions(tree, labeling, 2 * period + residue)
            high = positions(tree, labeling, 3 * period + residue)
            slopes = tuple(row[u + period] - row[u] for row in low for u in range(period))
            bases = tuple(value for row in low for value in row[:period])
            rates = tuple(upper[u] - lower[u] for upper, lower in zip(high, low) for u in range(period))
            groups[slopes].add((rates, bases))
    exceptions = set()
    for signatures in groups.values():
        for left, right in combinations(signatures, 2):
            quotient = exceptional_quotient(left, right)
            if quotient is not None:
                exceptions.add(quotient)
    return sum(map(len, groups.values())), exceptions


def verify_saturation(blocks):
    period = factorial(blocks - 1)
    labelings = factorial(blocks)
    threshold = 2 if blocks == 2 else max(1, blocks - 1)
    expected = len(patterns(blocks, threshold)) * labelings
    for size in range(threshold, 2 * period):
        count = len(patterns(blocks, size)) * labelings
        if count != expected:
            raise ValueError(f"size {size} has {count} outputs, expected {expected}")
        patterns.cache_clear()
    for residue in range(period):
        generic_count, exceptions = tail_signatures(blocks, period, residue)
        if generic_count != expected:
            raise ValueError(f"residue {residue} has {generic_count} tail outputs, expected {expected}")
        for quotient in exceptions:
            size = period * quotient + residue
            count = len(patterns(blocks, size)) * labelings
            if count != expected:
                raise ValueError(f"size {size} has {count} outputs, expected {expected}")
            patterns.cache_clear()
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=int, choices=range(1, 256))
    print(verify_saturation(parser.parse_args().blocks))

"""Check every block size for a fixed number of blocks using affine position maps."""
import argparse
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import factorial, lcm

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


@cache
def coefficients(tree, blocks):
    """Return (size slope, index slope, period) for each leaf."""
    if tree is None:
        return ((Fraction(0), Fraction(1), 1),)
    shuffle, split, left, right = tree
    leaves = []
    for child, size, shift in ((left, split, 0), (right, blocks - split, split)):
        for size_slope, index_slope, period in coefficients(child, size):
            if shuffle:
                factor = Fraction(blocks, size)
                size_slope *= factor
                index_slope *= factor
                period = lcm(period, size_slope.denominator, index_slope.denominator)
            else:
                size_slope += shift
            leaves.append((size_slope, index_slope, period))
    return tuple(leaves)


def tail_signatures(blocks, group, period, residue):
    """Count generic patterns and find sizes where two leaf signatures can meet."""
    patterns = set()
    leaves_by_slope = defaultdict(set)
    labels = bytes(range(blocks))
    for tree in group:
        low = positions(tree, labels, 2 * period + residue)
        high = positions(tree, labels, 3 * period + residue)
        signature = []
        for row, upper in zip(low, high):
            slopes = tuple(row[u + period] - row[u] for u in range(period))
            bases = tuple(row[:period])
            rates = tuple(y - x for x, y in zip(bases, upper))
            leaf = (rates, bases)
            leaves_by_slope[slopes].add(leaf)
            signature.append((slopes, leaf))
        # Sorting forgets the original label without discarding any leaf.
        patterns.add(tuple(sorted(signature)))
    exceptions = set()
    for leaves in leaves_by_slope.values():
        for left, right in combinations(leaves, 2):
            quotient = exceptional_quotient(left, right)
            if quotient is not None:
                exceptions.add(period * quotient + residue)
    return len(patterns), exceptions


def verify_saturation(blocks):
    groups = defaultdict(list)
    periods = {}
    for tree in trees(blocks):
        leaves = coefficients(tree, blocks)
        slopes = tuple(sorted(index for _, index, _ in leaves))
        groups[slopes].append(tree)
        periods[tree] = lcm(*(period for _, _, period in leaves))
    # Beyond this cutoff, trees from different slope groups cannot coincide.
    common_period = lcm(*periods.values())
    cutoff = 1
    earlier_periods = set()
    grouped_periods = []
    for group in groups.values():
        tree_periods = {periods[tree] for tree in group}
        group_period = lcm(*tree_periods)
        grouped_periods.append((group, group_period))
        # The indices 0 and the pair period already distinguish different slopes.
        cutoff = max(cutoff, 2 * group_period)
        for left in earlier_periods:
            for right in tree_periods:
                cutoff = max(cutoff, 1 + lcm(left, right))
        earlier_periods.update(tree_periods)
    threshold = 2 if blocks == 2 else max(1, blocks - 1)
    expected = len(patterns(blocks, threshold))
    exceptions = set(range(threshold, cutoff))
    generic_by_group = []
    for group, period in grouped_periods:
        counts = []
        for residue in range(period):
            count, collisions = tail_signatures(blocks, group, period, residue)
            counts.append(count)
            exceptions.update(collisions)
        generic_by_group.append(counts)
    for residue in range(common_period):
        generic_total = sum(counts[residue % len(counts)] for counts in generic_by_group)
        if generic_total != expected:
            raise ValueError(f"residue {residue} has {generic_total} tail outputs, expected {expected}")
    for size in sorted(size for size in exceptions if size >= threshold):
        count = len(patterns(blocks, size))
        if count != expected:
            raise ValueError(f"size {size} has {count} canonical outputs, expected {expected}")
        patterns.cache_clear()
    return expected * factorial(blocks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=int, choices=range(1, 256))
    print(verify_saturation(parser.parse_args().blocks))

"""Check every block size for a fixed number of blocks using affine position maps."""
import argparse
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import factorial, lcm

from check import faro, patterns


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
    return faro(left, right)


def positions(tree, labels, size):
    rows = [[] for _ in labels]
    for position, label in enumerate(evaluate(tree, labels, size)):
        rows[label].append(position)
    return rows


def exceptional_quotient(left, right):
    """Return the only possible meeting point of two affine position lines."""
    left_rate, left_base = left
    right_rate, right_base = right
    if left_rate == right_rate:
        return None
    offset, remainder = divmod(right_base - left_base, left_rate - right_rate)
    # Bases use quotient one, and the affine tail only covers quotient two onward.
    if remainder or offset < 1:
        return None
    return offset + 1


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


@cache
def period_displacements(tree, blocks, period):
    """Scale each leaf slope to an integer displacement over one period."""
    return tuple(
        (int(size_slope * period), int(index_slope * period))
        for size_slope, index_slope, _ in coefficients(tree, blocks)
    )


def tail_signatures(blocks, group, period, residue):
    """Count generic patterns and find sizes where two leaf signatures can meet."""
    patterns = set()
    leaves_by_slope = defaultdict(set)
    labels = bytes(range(blocks))
    for tree in group:
        low = positions(tree, labels, period + residue)
        signature = []
        # The common period clears every intermediate denominator. Its
        # displacement therefore commutes with each Faro floor operation.
        for row, (rate, stride) in zip(low, period_displacements(tree, blocks, period)):
            bases = tuple(row[:period])
            leaf = (rate, bases)
            leaves_by_slope[stride].add(leaf)
            signature.append((stride, leaf))
        # Sorting forgets the original label without discarding any leaf.
        patterns.add(tuple(sorted(signature)))
    exceptions = set()
    for leaves in leaves_by_slope.values():
        # A width shift moves all residues by the same rate, so
        # differences from the first residue stay fixed.
        by_relative_positions = defaultdict(list)
        for rate, bases in leaves:
            origin = bases[0]
            profile = tuple(base - origin for base in bases[1:])
            by_relative_positions[profile].append((rate, origin))
        for lines in by_relative_positions.values():
            for left, right in combinations(lines, 2):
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

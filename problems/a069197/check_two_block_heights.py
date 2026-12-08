"""Enumerate the two-block A069197 cycles of a given maximum height."""
import argparse
from fractions import Fraction
from math import ceil, floor, gcd


def simplest_fraction(left, right):
    """Return a fraction with minimal denominator in a positive closed interval."""
    integer = ceil(left)
    if integer <= right:
        return Fraction(integer)
    whole = floor(left)
    return whole + 1 / simplest_fraction(1 / (right - whole), 1 / (left - whole))


def boundary_candidates(height):
    separation = Fraction(1, (5 * height) ** 2)
    pending = [(Fraction(1), Fraction(0))]
    candidates = set()
    while pending:
        slope, offset = pending.pop()
        left, right = sorted((offset - slope / 3, offset + slope / 2))
        if right - left >= separation:
            pending.append((slope / 18, offset + slope / 18))
            pending.append((-slope / 9, offset))
            continue
        # The integer shift makes the interval positive without changing denominators.
        ratio = simplest_fraction(left + 1, right + 1) - 1
        p, q = ratio.numerator, ratio.denominator
        if q > 5 * height:
            continue
        x, y = q + 3 * p, q - 2 * p
        common = gcd(x, y)
        x, y = x // common, y // common
        if 0 < min(x, y) and max(x, y) <= height:
            candidates.add((x, y))
    return candidates


def apply_block(pair, block, height):
    x, y = pair
    for divisor in block:
        total = x + y
        chosen = 3 if total % 3 == 0 else 2 if total % 2 == 0 else 1
        if chosen != divisor:
            return None
        x, y = y, total // divisor
        if max(x, y) > height:
            return None
    return x, y


def cycles_at_height(height):
    candidates = boundary_candidates(height)
    edges = {}
    for pair in candidates:
        for block in ((1, 2, 3, 3), (1, 3, 3)):
            target = apply_block(pair, block, height)
            if target in candidates:
                edges[pair] = (target, len(block))
                break
    visited = set()
    for start in sorted(edges):
        path = {}
        node = start
        steps = 0
        while node in edges and node not in visited and node not in path:
            path[node] = steps
            node, length = edges[node]
            steps += length
        if node in path:
            yield steps - path[node], node
        visited.update(path)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('height', type=int)
    args = parser.parse_args()
    if args.height < 1:
        parser.error('height must be positive')
    cycles = sorted(cycles_at_height(args.height))
    print(f'Height: {args.height}; cycles: {len(cycles)}; positions: {sum(p for p, _ in cycles)}')
    for period, (x, y) in cycles:
        print(f'Cycle {period}: {x} {y}')

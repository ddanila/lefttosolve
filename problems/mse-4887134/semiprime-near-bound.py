#!/usr/bin/env python3
"""Check semiprime shapes near the lower bound on k for each shared valuation."""

import argparse
from math import isqrt


def candidates(v, j):
    """Yield all possible ordered multipliers a <= b for k = 3v+j with j < v."""
    q = 1 << v
    s = 1 << j
    # t = (a+b)/q satisfies 3 <= t <= s < q and 9a <= 2s.
    # Write 3a²-t = hq. Then 3at = s+h and h is bounded by 3a²/q.
    max_a = 2 * s // 9
    max_h = 3 * max_a * max_a // q
    for h in range(-s % 3, max_h + 1, 3):
        lo = isqrt(h * q // 3) + 1
        hi = max_a
        target = s + h
        # The left side is strictly increasing whenever 3a²-hq > 0.
        while lo < hi:
            mid = (lo + hi) // 2
            if 3 * mid * (3 * mid * mid - h * q) < target:
                lo = mid + 1
            else:
                hi = mid
        a = lo
        t = 3 * a * a - h * q
        if a <= max_a and 3 * a * t == target and a % 2:
            b = q * t - a
            if b >= a:
                assert a + b + 3 * q * a * b == q * q * s
                yield a, b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('extra', type=int, help='maximum j above floor(v/2)')
    args = parser.parse_args()
    if not (3 <= args.first <= args.last and args.extra >= 0):
        parser.error('require 3 <= first <= last and extra >= 0')

    checked = found = 0
    for v in range(args.first, args.last + 1):
        for j in range((v + 4) // 2, min(v - 1, v // 2 + args.extra) + 1):
            checked += 1
            for a, b in candidates(v, j):
                found += 1
                print(f'v={v} k={3 * v + j} a={a} b={b}', flush=True)
    print(f'Checked {checked} valuation/exponent pairs, found {found} semiprime shapes.')


if __name__ == '__main__':
    main()

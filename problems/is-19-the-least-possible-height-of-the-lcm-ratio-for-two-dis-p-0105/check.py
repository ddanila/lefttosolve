#!/usr/bin/env python3
"""Check both continued-fraction scans against direct integer enumeration.

Run this script under scripts/capped.sh with the compiled search executable.
Use --full to reproduce the extended 131072-bit search.
"""

import argparse
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DEFECTS = {2, 4, 6, 8, 12, 24}
HEIGHTS = {
    (1, 7): 66, (3, 11): 26, (4, 13): 34, (5, 11): 26, (5, 13): 34,
    (6, 13): 34, (6, 17): 19, (10, 17): 57, (11, 23): 45, (13, 31): 22,
}


def require(test, message):
    if not test:
        raise ValueError(message)


def block(t):
    return range(t - 2, t + 3)


def actual(n, m):
    q = Fraction(lcm(*block(m + 3)), lcm(*block(n + 3)))
    return max(q.numerator, q.denominator)


def ratio_set(cap):
    # Reverse construction. Test whether any permitted defects leave both
    # reduced terms <= cap, without iterating over candidate LCM ratios.
    values = set()
    for a in range(2, 12 * cap + 1):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            if any(max(a*v, b*u) <= cap*gcd(a*v, b*u)
                   for u, v in product(DEFECTS, repeat=2)):
                values.add((a, b))
    require(len(values) == {18: 454, 19: 580}[cap], "wrong ratio count")
    require((32, 1) in values, "missing rational fifth power")
    return values


def direct(bits, ratios):
    # Include ratio 32. The two polynomial inequalities in the Lean proof
    # show that it cannot produce an integer pair even beyond this loop.
    found = set()
    products = [prod(block(i)) for i in range(3 * (1 << bits) + 1)]
    for y in range(4, (1 << bits) + 1):
        den = products[y]
        for x in range(y+1, 3*y):
            num = products[x]
            g = gcd(num, den)
            pair = num//g, den//g
            if pair in ratios:
                found.add((*pair, x, y))
    return found


def read_rows(text, bits, ratios):
    result = set()
    for line in text.splitlines():
        a, b, x, y = row = tuple(map(int, line.split()))
        require(row not in result, "duplicate row")
        require((a, b) in ratios and (a, b) != (32, 1), "unexpected ratio")
        require(4 <= y <= (1 << bits) and y < x < 3*y, "outside search")
        require(prod(block(x))*b == prod(block(y))*a, "incorrect product")
        result.add(row)
    return result


def compare(exe, bits, cap, ratios, reference):
    for method in (1, 2):
        run = subprocess.run(
            [exe, str(bits), str(method), str(cap)],
            capture_output=True, check=True, text=True,
        )
        rows = read_rows(run.stdout, bits, ratios)
        require(rows == reference, f"hits differ for {bits} {method} {cap}")
        if bits >= 30000:
            print(run.stderr, end="")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("executable", type=Path)
    args.add_argument("--full", action="store_true")
    options = args.parse_args()
    exe = options.executable.resolve()
    # Allow parsing large coordinates only up to the number of digits needed.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(46000)
    lean = (HERE / "Bound.lean").read_text()
    table = lean.split("def Listed", 1)[1].split("/--", 1)[0]
    listed = [(int(x), int(y)) for x, y in re.findall(r"n = (\d+) ∧ m = (\d+)", table)]
    require(listed == sorted(HEIGHTS), "Lean pair table differs")
    for pair, height in HEIGHTS.items():
        require(actual(*pair) == height, "wrong LCM height")
    for t in range(4, 1025):
        d, rem = divmod(prod(block(t)), lcm(*block(t)))
        require(not rem and d in DEFECTS, "unexpected defect")
    for upper, c in ((Fraction(8, 5), 1), (Fraction(19, 8), 2), (Fraction(3), 3)):
        bound = Fraction(256, 251)*(upper-1/upper) + Fraction(1, 2048)
        require(bound < c, "rounding bound is too large")
    require(12*19 < 3**5, "invalid upper endpoint")
    # Include ranges where each of the ten spaced rows first appears.
    for cap, expected in ((18, 74), (19, 87)):
        ratios = ratio_set(cap)
        ground = direct(10, ratios)
        require(len(ground) == expected, "wrong direct match count")
        for bits in range(4, 11):
            small = {row for row in ground if row[-1] <= (1 << bits)}
            compare(exe, bits, cap, ratios, small)
        spaced = {(y-3, x-3) for _, _, x, y in ground if x >= y+5}
        expected_pairs = set(HEIGHTS)
        if cap == 18:
            expected_pairs -= {(6, 17), (10, 17)}
        require(spaced == expected_pairs, "spaced pairs differ")
        require({t for t in spaced if actual(*t) <= cap}
                == ({(6, 17)} if cap == 19 else set()), "exception list differs")
        compare(exe, 30000, cap, ratios, ground)
        if options.full and cap == 19:
            compare(exe, 131072, cap, ratios, ground)
            saved = read_rows((HERE / "products.txt").read_text(), 131072, ratios)
            require(saved == ground, "stored extended results differ")
        print(f"height cap {cap}, {len(ratios)} ratios, {len(ground)} product matches, "
              f"{len(spaced)} spaced")
    print("All checks passed.")


if __name__ == "__main__":
    main()

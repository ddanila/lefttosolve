"""Replay the support search on the checked +D tables using Python integers."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path

from audit import GAP, PRIMES, audit

N = len(PRIMES)
SLOTS = 1 << N
ALL = (1 << SLOTS) - 1


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def supports():
    """Each prime is absent, in x, or in y. The prime 2 is always in x."""
    for assignment in product((0, 1, 2), repeat=N - 1):
        left, right = 1, 0
        for i, side in enumerate(assignment, start=1):
            if side == 1:
                left |= 1 << i
            elif side == 2:
                right |= 1 << i
        yield left, right


def classes():
    """Bit j denotes the j-th choice of exponent parities for the twelve primes."""
    cols = [sum(1 << j for j in range(SLOTS) if j & (1 << i)) for i in range(N)]
    parity, any_odd, value = [0], [0], [1]
    for p, col in zip(PRIMES, cols, strict=True):
        parity += [row ^ col for row in parity]
        any_odd += [row | col for row in any_odd]
        value += [x * p for x in value]

    def indices(predicate):
        return sum(1 << i for i, p in enumerate(PRIMES) if predicate(p))

    # Odd units modulo 8 are distinguished by these two characters.
    low = indices(lambda p: p % 4 == 3)
    high = indices(lambda p: p % 8 in (3, 5))
    flips, plus, minus = {}, {}, {}
    for q in (*PRIMES, 293):
        nonsquares = set(range(1, q)) - {z * z % q for z in range(1, q)}
        flips[q] = sum(1 << i for i, p in enumerate(PRIMES) if p % q in nonsquares)
        plus[q] = GAP % q in nonsquares
        minus[q] = -GAP % q in nonsquares

    def choose(signs, negative):
        return signs if negative else ~signs

    def screen(left, right):
        # The operands agree mod 293. Absent primes have parity zero.
        z = ALL & ~parity[flips[293]] & ~any_odd[(SLOTS - 1) ^ (left | right)]
        for source, opposite, target in [(left, right, plus), (right, left, minus)]:
            for i in bits(opposite):
                q = PRIMES[i]
                z &= choose(parity[flips[q] & source], target[q])
                if not z:
                    return 0
        for q, column in [(3, 2), (5, 4)]:
            if (left | right) & column:
                continue
            # Among nonzero residues, mod 3 forces one pair of signs.
            # Mod 5 forbids one pair of signs.
            x = parity[left & flips[q]]
            y = parity[right & flips[q]]
            if q == 3:
                z &= choose(x, minus[q]) & choose(y, plus[q])
            else:
                z &= ~(choose(x, plus[q]) & choose(y, plus[q]))

        def matching_y(x_mod_8):
            y = (x_mod_8 - GAP) % 8
            return choose(parity[right & low], y % 4 == 3) & choose(
                parity[right & high], y in (3, 5)
            )

        # Any exponent of 2 above 2 produces 0. Exponent 2 produces 4.
        # With exponent 1 the odd part determines whether x is 2 or 6.
        odd = parity[left & low]
        single = (odd & matching_y(6)) | (~odd & matching_y(2))
        return z & (matching_y(0) | (~cols[0] & matching_y(4)) | (cols[0] & single))

    for left, right in supports():
        for j in bits(screen(left, right)):
            # Use positive representatives 1 and 2 for the exponents.
            a = value[left] * value[left & ~j]
            b = value[right] * value[right & ~j]
            yield left, right, a, b


@lru_cache(maxsize=256)
def bands(radix, weights):
    """Group all digit tuples by the sum of weight times digit, modulo the radix."""
    if not weights:
        return (1,) + (0,) * (radix - 1)
    old = bands(radix, weights[:-1])
    width = radix ** (len(weights) - 1)
    return tuple(
        sum(old[(i - d * weights[-1]) % radix] << (d * width) for d in range(radix))
        for i in range(radix)
    )


def allowed(rule, radix, left, right, a, b):
    q, h, t, g, one, two, side, tags, table = rule
    u, v = pow(a, h, q), pow(b, h, q)
    if side:

        def tag(z):
            return ((tags >> (8 * z)) & 255) if tags else z % side

        offset = (tag(u) * side + tag(v)) * radix**2
        code = (table >> offset) & ((1 << radix**2) - 1)
    else:
        # Here q divides the gap and the two final residues must agree.
        code = sum(
            1 << (i + radix * j)
            for i in range(radix)
            for j in range(radix)
            if u * g**i % q == v * g**j % q
        )
    if not code:
        return 0

    def weights(z, primes):
        if t and z % t == 0:
            return tuple(int(p == t) for p in primes)
        return tuple(
            1 if (one >> p) & 1 else 2 if (two >> p) & 1 else 0 for p in primes
        )

    x = bands(radix, weights(a, left) + (0,) * len(right))
    y = bands(radix, (0,) * len(left) + weights(b, right))
    return sum(x[k % radix] & y[k // radix] for k in bits(code))


def advance(index, primes, a, radix, period):
    for p in primes:
        index, digit = divmod(index, radix)
        a *= p ** (period * digit)
    return a, index


def replay(file, pin_two):
    rules = defaultdict(list)
    for level, fields in audit(file):
        rules[int(level)].append(tuple(int(s, 0) for s in fields.split(", ")))
    assert set(rules) == {4, 6, 12, 24, 48}
    counts = Counter()

    def visit(level, left, right, a, b):
        counts[level] += 1
        radix = 3 if level == 6 else 2
        z = (1 << radix ** (len(left) + len(right))) - 1
        if level == 4:
            weights = (0,) * len(left) + tuple(int(p**2 % 16 == 9) for p in right)
            z = sum(
                mask
                for d, mask in enumerate(bands(2, weights))
                if (b * 9**d + GAP) % 16 in (0, a % 16, 4 * a % 16)
            )
        for rule in rules[level]:
            if not z:
                return
            z &= allowed(rule, radix, left, right, a, b)
        if not z:
            return
        assert level < 48, (left, right, a, b, z)
        if level == 4:
            # Period 4 is only a precheck. Start the ternary lift at period 2.
            visit(6, left, right, a, b)
            return
        for j in bits(z):
            x, rest = advance(j, left, a, radix, level // radix)
            y, rest = advance(rest, right, b, radix, level // radix)
            assert not rest
            visit(level * 2, left, right, x, y)

    for u, v, a, b in classes():
        if pin_two and (b + GAP) % 8:
            u &= ~1
        visit(
            4,
            tuple(PRIMES[i] for i in bits(u)),
            tuple(PRIMES[i] for i in bits(v)),
            a,
            b,
        )

    expected = (
        (49_076, 30_150, 284_049, 21_366, 1_237)
        if pin_two
        else (49_076, 33_782, 436_354, 21_366, 1_237)
    )
    for period, n in zip((4, 6, 12, 24, 48), expected, strict=True):
        print(f"Period {period:2d}   {counts[period]:6d} inputs")
        assert counts[period] == n
    print("No lift to period 48 survived")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument(
        "--without-pin",
        action="store_true",
        help="keep the exponent of two free in every case",
    )
    args = parser.parse_args()
    replay(args.proof, not args.without_pin)

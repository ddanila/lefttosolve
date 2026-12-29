"""Cross-check Xiru An, Theorem 1, for r = 4 below 2**42.

The height estimate is external. This script uses no input tables.
Run with Python 3.10+ and assertions enabled.
"""

from hashlib import sha256
from itertools import combinations
from math import gcd

BOUND = 2**42


def primes():
    """Each smallest possible contribution p**4 must be below BOUND."""
    found = []
    p = 2
    while p**4 < BOUND:
        if all(p % q for q in found if q*q <= p):
            found.append(p)
        p += 1
    return found


def full_by_primes():
    """Unique prime powers with increasing bases and exponents at least four."""
    ps = primes()

    def extend(start, value):
        yield value
        for index in range(start, len(ps)):
            p = ps[index]
            extra = value * p**4
            if extra >= BOUND:
                break
            while extra < BOUND:
                yield from extend(index + 1, extra)
                extra *= p

    values = sorted(extend(0, 1))
    assert len(set(values)) == len(values)
    return values


def full_by_powers():
    """An's parameterization. Every e >= 4 lies in 4*N + {4,5,6,7}."""
    values = {1}
    for exponent in [7, 6, 5, 4]:
        new = set()
        for v in values:
            n = 1
            while v * n**exponent < BOUND:
                new.add(v * n**exponent)
                n += 1
        values = new
    return values


def check_direct(values):
    """Test a+b=c directly with a <= b. No parity or residue filters."""
    full = set(values)
    pairs = hits = 0
    for i, a in enumerate(values):
        for j in range(i, len(values)):
            b = values[j]
            if a+b >= BOUND:
                break
            pairs += 1
            if a+b in full:
                hits += 1
                if gcd(a, b) == 1:
                    raise ValueError(f"primitive solution {a} + {b} = {a+b}")
    return pairs, hits


def check_signed(values):
    """Match the independent odd-pair table in section 2 of the paper."""
    odd = [v for v in values if v % 2]
    even = set(values).difference(odd)
    assert all(v % 16 == 0 for v in even)
    possible = hits = primitive = 0
    for x, y in combinations(odd, 2):
        for e in (y-x, y+x):
            if e % 16 == 0:
                possible += 1
                if e in even:
                    hits += 1
                    primitive += int(gcd(x, y) == 1)
    return len(odd), possible, hits, primitive


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    values = full_by_primes()
    assert values == sorted(full_by_powers())
    assert len(values) == 9325
    print(len(values), "values", values[:5], values[-3:])
    print("SHA256", sha256("".join(f"{n}\n" for n in values).encode()).hexdigest())
    signed = check_signed(values)
    print("Odd count, candidates, hits, primitive", signed)
    assert signed == (2487, 879339, 2966, 0)
    pairs, hits = check_direct(values)
    print("Direct pairs, hits, primitive", pairs, hits, 0)
    # All-even triples are omitted by the odd-pair test.
    full = set(values)
    same_parity = sum(a % 2 == 0 and b % 2 == 0 and a+b in full
                      for i, a in enumerate(values) if a % 2 == 0 for b in values[i:])
    equal_odd = sum(2 * a in full for a in values if a % 2)
    assert hits == signed[2] + same_parity + equal_odd
    print("Verified the finite range under the external height bound.")


if __name__ == "__main__":
    main()

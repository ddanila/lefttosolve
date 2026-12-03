"""Generate the numerical square and remainder cover for A276830 R1.H1."""

import base64
from heapq import heapify, heappop, heappush
from math import isqrt
from textwrap import wrap

LIMIT = 100_000
SINGLETONS = {2, 3, 4, 9, 17, 21, 25, 33, 49, 109, 169, 189, 361, 841, 961, 12769, 19321}


def factor_sieve():
    least_factor = list(range(LIMIT + 1))
    for prime in range(2, isqrt(LIMIT) + 1):
        if least_factor[prime] == prime:
            for multiple in range(prime * prime, LIMIT + 1, prime):
                if least_factor[multiple] == multiple:
                    least_factor[multiple] = prime
    multiplicity = bytearray(LIMIT + 1)
    for n in range(2, LIMIT + 1):
        multiplicity[n] = 1 + multiplicity[n // least_factor[n]]
    return least_factor, multiplicity


def choose_squares(least_factor, multiplicity, required_mask, double_mask):
    masks = {}
    for root in range(1, isqrt(LIMIT - 1) + 1):
        prime = 2 * root + 1
        if least_factor[prime] != prime:
            continue
        square = root * root
        bits = bytearray((LIMIT + 8) // 8)
        for n in range(square + 1, LIMIT + 1):
            if multiplicity[n - square] <= 2:
                bits[n // 8] |= 1 << (n % 8)
        masks[square] = int.from_bytes(bits, "little")

    uncovered = required_mask
    needs_second = 0
    selected = []
    while uncovered or needs_second:
        needed = uncovered | needs_second
        square = max(masks, key=lambda s: ((masks[s] & needed).bit_count(), -s))
        hits = masks.pop(square)
        assert hits & needed
        selected.append(square)
        needs_second = (needs_second & ~hits) | (uncovered & hits & double_mask)
        uncovered &= ~hits
    return selected


def choose_remainders(squares, multiplicity):
    demand = bytearray(
        0 if n < 2 else 1 if n in SINGLETONS else 2
        for n in range(LIMIT + 1)
    )
    remaining = sum(demand)
    counts = [0] * LIMIT
    candidates = []
    for m in range(1, LIMIT):
        if multiplicity[m] <= 2:
            counts[m] = sum(m + square <= LIMIT for square in squares)
            candidates.append((-counts[m], m))
    heapify(candidates)

    selected = []
    while remaining:
        score, m = heappop(candidates)
        if -score != counts[m]:
            continue
        assert score < 0
        selected.append(m)
        counts[m] = -1
        for square in squares:
            n = m + square
            if n > LIMIT or not demand[n]:
                continue
            demand[n] -= 1
            remaining -= 1
            if demand[n] == 0:
                for other in squares:
                    rival = n - other
                    if 0 < rival < LIMIT and counts[rival] > 0:
                        counts[rival] -= 1
                        heappush(candidates, (-counts[rival], rival))
    return selected


def main():
    least_factor, multiplicity = factor_sieve()
    required_mask = ((1 << (LIMIT + 1)) - 1) ^ 3
    double_mask = required_mask ^ sum(1 << n for n in SINGLETONS)
    squares = choose_squares(least_factor, multiplicity, required_mask, double_mask)
    remainders = choose_remainders(squares, multiplicity)
    assert len(squares) == 49 and len(remainders) == 10_277

    # Check the final cover independently of the incrementally maintained counts.
    remainder_mask = sum(1 << m for m in remainders)
    once = twice = 0
    for square in squares:
        assert isqrt(square)**2 == square
        prime = 2 * isqrt(square) + 1
        assert all(prime % d for d in range(2, isqrt(prime) + 1))
        shifted = remainder_mask << square
        twice |= once & shifted
        once |= shifted
    assert once & required_mask == required_mask
    assert twice & required_mask == double_mask

    # Factor labels 0 and 1 mean remainder 1 and a prime remainder.
    # Labels above 1 select a small prime divisor, indexed from label 2.
    small_primes = [p for p in range(2, isqrt(LIMIT) + 1) if least_factor[p] == p]
    labels = {p: index for index, p in enumerate(small_primes, 2)}
    packed = bytearray()
    for m in sorted(remainders):
        p = least_factor[m]
        q, residual = divmod(m, p)
        assert residual == 0
        assert all(
            f == 1 or all(f % d for d in range(2, isqrt(f) + 1))
            for f in (p, q)
        )
        label = 0 if m == 1 else 1 if q == 1 else labels[p]
        assert m < 2**17 and label < 2**7
        packed.extend(((m << 7) | label).to_bytes(3, "big"))

    print("roots", *(isqrt(square) for square in squares))
    print("small primes", *small_primes)
    print("\n".join(wrap(base64.b64encode(packed).decode("ascii"), 100)))


if __name__ == "__main__":
    main()

"""Check the Erdős 470 branch with fixed factors 3³, 7³, and 13²."""

import argparse
import json
from math import isqrt

LIMIT = 10**21
FIXED = [(3, 27, 40, 13), (7, 343, 400, 57), (13, 169, 183, 14)]
# Explicit excess representations for the four cases left by greedy selection
# and the bounded bitset. Every witness is checked against its enumerated n.
WITNESSES = {
    26950082698045143: [7593711664707, 692039203401, 22323845271,
                        132093759, 1681533, 28987, 49, 7],
    44143050654022355217: [847096594846047, 16850621454093, 309652734807,
                           4425074199, 113463441, 1772281, 23653, 1029, 13, 3],
    23402337571366299: [12908073674223, 1418581413067, 30517211907,
                        782492613, 34193957, 311799, 1833, 3],
    1452078494981598393: [24667105423779, 354863008773, 11325352311,
                          53195233, 1181817, 1281, 13, 7],
}

def find_witness(n, sigma, factors):
    excess = sigma - 2 * n
    divisors = [1]
    for p, power, _, _ in factors:
        powers = [1]
        while powers[-1] < power:
            powers.append(powers[-1] * p)
        divisors = [d * q for d in divisors for q in powers if d * q <= excess]
    divisors.sort(reverse=True)
    for reserve in (0, 100, 1000, 10000, 100000, 1000000):
        remaining = excess
        selected = []
        for d in divisors:
            if d <= reserve:
                break
            if d <= remaining:
                selected.append(d)
                remaining -= d
            if remaining == 0:
                return selected
        if remaining <= reserve:
            mask = (1 << (remaining + 1)) - 1
            sums = 1
            history = []
            for d in divisors:
                if d <= remaining:
                    history.append((d, sums))
                    sums = (sums | (sums << d)) & mask
            if sums >> remaining:
                # Walk back through the bitsets to recover distinct summands.
                for d, earlier in reversed(history):
                    if not ((earlier >> remaining) & 1):
                        selected.append(d)
                        remaining -= d
                return selected
    return WITNESSES.get(n)


def search(n, sigma, slots, p, factors):
    if slots == 0:
        if sigma > 2 * n and all(
            sigma // total * previous < 2 * (n // q)
            for q, _, total, previous in factors
        ):
            yield n, sigma, factors
        return
    if sigma >= 2 * n:
        return
    # All remaining primes are at least p, and each abundancy factor
    # is strictly less than p/(p-1).
    while n * p**slots < LIMIT and sigma * p**slots > 2 * n * (p - 1)**slots:
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            power, total, previous = p, 1 + p, 1
            while n * power * p**(slots - 1) < LIMIT:
                yield from search(n * power, sigma * total, slots - 1, p + 2,
                                  factors + [(p, power, total, previous)])
                # At any larger exponent this partial product is already
                # a nondeficient proper divisor.
                if sigma * total >= 2 * n * power:
                    break
                power *= p
                previous, total = total, total + power
        p += 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true", help="emit certificate rows as JSON Lines")
    args = parser.parse_args()
    count = 0
    unresolved = []
    witnesses_used = set()
    for n, sigma, factors in search(27 * 343 * 169, 40 * 400 * 183, 4, 31, FIXED):
        count += 1
        witness = find_witness(n, sigma, factors)
        if (witness is None or sum(witness) != sigma - 2 * n
                or len(set(witness)) != len(witness)
                or not all(0 < d < n and n % d == 0 for d in witness)):
            unresolved.append((n, sigma - 2 * n))
            continue
        if witness is WITNESSES.get(n):
            witnesses_used.add(n)
        if args.witnesses:
            powers = []
            for p, power, _, _ in factors:
                exponent = 0
                while power > 1:
                    power //= p
                    exponent += 1
                powers.append((p, exponent))
            print(json.dumps([powers, witness], separators=(",", ":")))
    if not args.witnesses:
        print(f"{count} primitive abundant; {len(unresolved)} unresolved")
    if unresolved or witnesses_used != WITNESSES.keys():
        raise SystemExit(f"unresolved cases: {unresolved[:10]}; witnesses used: {witnesses_used}")


if __name__ == "__main__":
    main()

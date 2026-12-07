#!/usr/bin/env python3
"""Generate the Lean witness and Pratt tables for lengths 3, 5, 7, and 9."""

from itertools import permutations
from math import isqrt


def patterns(half_length, labels=(), class_count=0):
    if len(labels) == half_length:
        yield labels + labels[-2::-1]
        return

    for label in range(class_count + 1):
        yield from patterns(
            half_length, (*labels, label), class_count + (label == class_count)
        )


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def witness_pairs():
    for half_length in range(2, 6):
        for key in patterns(half_length):
            class_count = max(key) + 1
            weights = [
                sum(10**i for i, label in enumerate(key) if label == target)
                for target in range(class_count)
            ]
            if any(all(weight % d == 0 for weight in weights) for d in (3, 41, 239)):
                continue

            witnesses = []
            for digits in permutations(range(10), class_count):
                if digits[0] not in (1, 3, 7, 9):
                    continue
                value = sum(digit * weight for digit, weight in zip(digits, weights))
                if prime(value):
                    witnesses.append(value)
                    if len(witnesses) == 2:
                        yield tuple(witnesses)
                        break
            else:
                raise ValueError(f"Pattern without two prime witnesses: {key}")


def prime_factors(value):
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors.append(divisor)
            value //= divisor
        divisor += 1
    if value > 1:
        factors.append(value)
    return factors


def prime_nodes(pairs):
    nodes = {2: (0, [])}

    def add(value):
        if value in nodes:
            return

        factors = prime_factors(value - 1)
        distinct_factors = set(factors)
        witness = next(
            a for a in range(2, value)
            if pow(a, value - 1, value) == 1
            and all(pow(a, (value - 1) // q, value) != 1 for q in distinct_factors)
        )
        nodes[value] = witness, factors
        for factor in factors:
            add(factor)

    for x, y in pairs:
        add(x)
        add(y)
    return nodes


def main():
    pairs = list(witness_pairs())
    nodes = prime_nodes(pairs)
    indices = {value: i for i, value in enumerate(sorted(nodes))}
    rows = []
    for value, (witness, factors) in sorted(nodes.items()):
        dependencies = [indices[factor] for factor in factors]
        rows.append(f"⟨{value}, {witness}, {dependencies}⟩")
    print("private def prefixNodes : Array PrimeNode := #[")
    print("  " + ",\n  ".join(rows) + "]")

    entries = [f"({indices[x]}, {indices[y]})" for x, y in pairs]
    print("\nprivate def prefixIndices : List (ℕ × ℕ) :=")
    print("  [" + ",\n   ".join(
        ", ".join(entries[i:i + 7]) for i in range(0, len(entries), 7)
    ) + "]")


if __name__ == "__main__":
    main()

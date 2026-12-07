#!/usr/bin/env python3
"""Generate the Lean witness and primality tables for the checked prefixes."""

from argparse import ArgumentParser
from functools import reduce
from itertools import permutations
from math import gcd, isqrt
from subprocess import check_output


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


def prime_nodes(pairs, factorization=prime_factors, partial=False):
    nodes = {2: (0, [])}

    def add(value):
        if value in nodes:
            return

        factors = factorization(value - 1)
        if partial:
            product = 1
            for i, factor in enumerate(factors):
                product *= factor
                if product * product > value:
                    factors = factors[:i + 1]
                    break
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


def screen_prime(value):
    """Select witnesses for the generator. Lean independently checks primality."""
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if value in bases:
        return True
    if value < 2 or any(value % base == 0 for base in bases):
        return False

    odd = value - 1
    twos = 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    for base in bases:
        residue = pow(base, odd, value)
        if residue in (1, value - 1):
            continue
        for _ in range(twos - 1):
            residue = residue * residue % value
            if residue == value - 1:
                break
        else:
            return False
    return True


def external_factors(value):
    return list(map(int, check_output(["factor", str(value)], text=True).split()[1:]))


def aligned_rows():
    for key in patterns(6):
        class_count = max(key) + 1
        weights = [
            sum(10**i for i, label in enumerate(key) if label == target)
            for target in range(class_count)
        ]
        common = reduce(gcd, weights)
        if common > 1:
            yield ("divisor", external_factors(common)[0])
            continue

        witnesses = []
        for digits in permutations(range(10), class_count):
            if digits[0] not in (1, 3, 7, 9):
                continue
            value = sum(digit * weight for digit, weight in zip(digits, weights))
            if screen_prime(value):
                witnesses.append(value)
                if len(witnesses) == 2:
                    yield ("collision", *witnesses)
                    break
        else:
            representative = witnesses[0] if witnesses else sum(
                label * weight for label, weight in enumerate(weights)
            )
            yield ("keep", representative)


def print_eleven():
    rows = list(aligned_rows())
    nodes = prime_nodes(
        (row[1:] for row in rows if row[0] == "collision"), external_factors, partial=True
    )
    indices = {value: i for i, value in enumerate(sorted(nodes))}
    entries = [
        f"⟨{value}, {witness}, {[indices[factor] for factor in factors]}⟩"
        for value, (witness, factors) in sorted(nodes.items())
    ]
    block_size = 32
    num_blocks = (len(entries) + block_size - 1) // block_size
    print(f"private def elevenSize : ℕ := {len(entries)}\n")
    for start in range(0, len(entries), block_size):
        print(f"private def elevenBlock{start} : Array PrimeNode := #[")
        print("  " + ",\n  ".join(entries[start:start + block_size]) + "]\n")

    def read_branch(start, end, indent):
        if end - start == 1:
            return f"{indent}elevenBlock{start * block_size}[i % {block_size}]!"
        mid = (start + end) // 2
        return "\n".join((
            f"{indent}if i < {mid * block_size} then",
            read_branch(start, mid, indent + "  "),
            f"{indent}else",
            read_branch(mid, end, indent + "  "),
        ))

    print("private def elevenRead (i : ℕ) : PrimeNode :=")
    print(read_branch(0, num_blocks, "  ") + "\n")

    witnesses = []
    allowed = []
    for row in rows:
        kind, *args = row
        if kind == "collision":
            witnesses.append(f".collision {indices[args[0]]} {indices[args[1]]}")
        elif kind == "divisor":
            witnesses.append(f".divisor {args[0]}")
        else:
            witnesses.append(".keep")
            allowed.append(args[0])
    print("private def elevenRows : List PatternWitness := [")
    print("  " + ",\n  ".join(
        ", ".join(witnesses[i:i + 10]) for i in range(0, len(rows), 10)
    ) + "]\n")
    print("private def elevenAllowed : List (List ℕ) :=")
    print(f"  ({allowed} : List ℕ).map fun p => firstOccurrences (Nat.digits 10 p)")



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--eleven", action="store_true", help="generate the eleven-digit table")
    if parser.parse_args().eleven:
        print_eleven()
        return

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

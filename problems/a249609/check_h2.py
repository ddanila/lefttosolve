"""Find the first H2 witness for each qualifying row in a finite prefix."""

import argparse
from collections import Counter
from math import comb


def evil(n: int) -> bool:
    return n.bit_count() % 2 == 0


def satisfies_premises(n: int) -> bool:
    power = 1 << (n.bit_length() - 1)
    remainder = n - power
    if not evil(remainder):
        return False
    if 0 < remainder and 2 * remainder - 1 < power and remainder * (remainder - 1) < power:
        if evil(remainder - 1) == evil(comb(remainder, 2)):
            return False
    elif evil(comb(n, 2)):
        return False
    return all(not evil(comb(n, k)) for k in range(3, 9))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stop", type=int, help="exclusive row bound")
    parser.add_argument("--max-index", type=int, default=128)
    args = parser.parse_args()
    counts = Counter()
    largest = (0, 0)
    for n in range(18, args.stop):
        if not satisfies_premises(n):
            continue
        for k in range(9, min(n // 2, args.max_index) + 1):
            if evil(comb(n, k)):
                counts[k] += 1
                largest = max(largest, (k, n))
                break
        else:
            raise SystemExit(f"No witness in the searched range for row {n}")
    print(f"Qualifying rows: {sum(counts.values())}")
    print(f"First-witness counts: {sorted(counts.items())}")
    print(f"Largest first index and its row: {largest}")


if __name__ == "__main__":
    main()

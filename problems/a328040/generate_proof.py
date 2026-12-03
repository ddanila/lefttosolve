"""Generate the Lean proof of A328040 R1.H1 on standard output."""

from argparse import ArgumentParser
from math import isqrt, prod
from pathlib import Path
import sys

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
OPTIONS = "set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\n"
ROWS = 9_998
BLOCK_SIZE = 128


def decode(path):
    return [ALPHABET.index(char) for char in "".join(path.read_text().split())]


def product_proofs():
    primes = [
        n for n in range(2, 1570) if all(n % d for d in range(2, isqrt(n) + 1))
    ]
    ends = [*range(0, 324, 64), 324, *range(388, 1570, 64), 1570]
    running = 1
    for lower, upper in zip(ends, ends[1:]):
        factor = prod(p for p in primes if lower <= p < upper)
        running *= factor
        print(f"\n{OPTIONS}private theorem prefix{upper} : intervalProduct 0 {upper} = {running} := by")
        print(f"  rw [← productStep (a := {lower}) (by decide : {lower} ≤ {upper}), prefix{lower}]")
        print(f"  have part : intervalProduct {lower} {upper} = {factor} := by decide +kernel")
        print("  rw [part]")
    print()
    print("private theorem prefixProduct_eq : prefixProduct = smallProduct 323 :=")
    print("  prefix324.symm.trans (intervalProduct_eq 323)")
    print("private theorem rotationProduct_eq : rotationProduct = smallProduct 1569 :=")
    print("  prefix1570.symm.trans (intervalProduct_eq 1569)")


def replay_proofs(rows):
    print("\nprivate theorem rank1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three")
    prime, rank = 3, 1
    ranges = []
    for number, start in enumerate(range(0, len(rows), BLOCK_SIZE)):
        block = rows[start:start + BLOCK_SIZE]
        last_prime = prime + 2 * sum(gap for gap, _ in block)
        end_rank = rank + len(block)
        previous = "rank1" if number == 0 else f"blockSound{number - 1}.1"
        print(f"\nprivate def block{number} : List (ℕ × ℕ) := [")
        for offset in range(0, len(block), 12):
            line = block[offset:offset + 12]
            suffix = "," if offset + 12 < len(block) else "]"
            print("  " + ", ".join(f"({gap}, {digit})" for gap, digit in line) + suffix)
        print(f"{OPTIONS}private theorem blockChecked{number} : replay {prime} block{number} = true := by decide +kernel")
        print(f"{OPTIONS}private theorem blockSound{number} : Nat.nth Nat.Prime {end_rank} = {last_prime} ∧")
        print(f"    ∀ j < {len(block)}, 0 < a ({rank} + j + 2) :=")
        print(f"  replay_sound prefixProduct_eq rotationProduct_eq {previous} blockChecked{number}")
        ranges.append((rank + 2, end_rank + 1, number))
        rank, prime = end_rank, last_prime
    return ranges


def dispatch(ranges, indent, bullet=""):
    if len(ranges) == 1:
        lower, _, number = ranges[0]
        print(f"{indent}{bullet}have h := blockSound{number}.2 (n - {lower}) (by omega)")
        print(f"{indent}{' ' * len(bullet)}convert h using 2 <;> omega")
        return
    split = len(ranges) // 2
    middle = ranges[split - 1][1]
    print(f"{indent}{bullet}by_cases h{middle} : n ≤ {middle}")
    nested = indent + " " * len(bullet)
    dispatch(ranges[:split], nested, "· ")
    dispatch(ranges[split:], nested, "· ")


def main():
    here = Path(__file__).resolve().parent
    parser = ArgumentParser()
    parser.add_argument("--tables", type=Path, default=here)
    args = parser.parse_args()
    rows = list(zip(decode(args.tables / "screened-prime-half-gaps.txt"),
                    decode(args.tables / "screened-shared-rotation-digits.txt"), strict=True))
    assert len(rows) == ROWS
    sys.stdout.write((here / "certificate-prefix.lean.in").read_text())
    product_proofs()
    ranges = replay_proofs(rows)
    print("\ntheorem OMA.solution : OMA.R_oeis_a328040_R1.H1 := by")
    print("  intro n hn hmax")
    dispatch(ranges, "  ")


if __name__ == "__main__":
    main()

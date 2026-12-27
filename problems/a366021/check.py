"""Recompute the A366021 prefix and compare it with the packed Lean data."""

import argparse
from math import gcd, isqrt
from pathlib import Path
import re


STEP = "oeis-a366021.R1.H2.R1.H3.R1.H1"
PROOF = Path(__file__).resolve().parents[2] / "proofs" / (STEP + ".lean")
LENGTH = 143393
LIMIT = 160000
BLOCK = 1024


def least_factors(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for j in range(p * p, limit + 1, p):
                if least[j] == j:
                    least[j] = p
    return least


def sequence(least):
    """Scan multiples, skipping only permanently used values at the head."""
    limit = len(least) - 1
    used = bytearray(limit + 1)
    used[1] = used[2] = 1
    first = list(range(limit + 1))
    values = [1, 2]
    while len(values) < LENGTH:
        i = len(values)
        previous = values[-1]
        best = limit + 1
        while previous > 1:
            p = least[previous]
            while previous % p == 0:
                previous //= p
            j = first[p]
            while j <= limit and used[j]:
                j += p
            first[p] = j
            for m in range(j, best, p):
                if not used[m] and (m > i or gcd(m, values[i - m]) > 1):
                    best = m
                    break
        if best > limit:
            raise ValueError(f"No candidate within {limit} at position {i + 1}")
        used[best] = 1
        values.append(best)
    return values


def unpack(text):
    """Read the leaves of the ordered decision tree, then decode each block."""
    tree = text.split("def words (k : Nat) : Nat :=", 1)[1].split("def hist", 1)[0]
    blocks = [int(s) for s in re.findall(r"\b\d{50,}\b", tree)]
    if len(blocks) != (LENGTH + BLOCK - 1) // BLOCK:
        raise ValueError("Unexpected number of packed blocks")
    for i in range(LENGTH):
        word = blocks[i // BLOCK]
        code = (word >> (9 * (i % BLOCK))) & 511
        if code < 480:
            yield i + ((word >> (9 * BLOCK)) & 16383) + code
        else:
            yield (word >> (9 * BLOCK + 14 + (code - 480) * 18)) & 262143


def check_masks(text, values, least):
    """Check all the prime masks and all the complete segment boundaries."""
    composites = bytearray((LIMIT + 8) // 8)
    for x in range(2, LIMIT + 1):
        if least[x] != x:
            composites[x // 8] |= 1 << (x % 8)
    composite_bits = int.from_bytes(composites, "little")
    sieve = re.search(r"^def sieve : Nat := (0x[0-9a-f]+)$", text, re.M)
    if not sieve or int(sieve[1], 16) != composite_bits:
        raise ValueError("Invalid composite sieve")
    used = bytearray(len(composites))
    used[0] = 6
    primes = 6
    for j, stop in enumerate(range(BLOCK, LENGTH + BLOCK, BLOCK), 1):
        start = max(2, stop - BLOCK)
        for x in values[start:stop]:
            used[x // 8] |= 1 << (x % 8)
        row = re.search(rf"^def m{j} : Nat := m{j - 1}(.*)$", text, re.M)
        if not row:
            raise ValueError(f"Missing prime mask {j}")
        for p in re.findall(r"1 <<< (\d+)", row[1]):
            primes |= 1 << int(p)
        cap = re.search(rf"^def b{j} : Nat := start sieve (\d+) m{j} (\d+)$",
                        text, re.M)
        if not cap:
            raise ValueError(f"Missing boundary {j}")
        f, high = map(int, cap.groups())
        mask = (composite_bits & ((1 << f) - 1)) | primes | (high << f)
        expected = int.from_bytes(used, "little")
        if primes != expected & ~composite_bits or mask != expected:
            raise ValueError(f"Incorrect boundary {j}")
    return j


def check_table(path, values):
    count = 0
    for line in path.read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            pos, x = map(int, line.split())
            count += 1
            if pos != count or pos > LENGTH or values[pos - 1] != x:
                raise ValueError(f"OEIS differs at term {pos}")
    if not count:
        raise ValueError("No terms in supplied table")
    print(f"Matched {count:,} published terms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="OEIS b366021.txt (optional)")
    parser.add_argument("--positions", action="store_true", help="print prime positions")
    args = parser.parse_args()
    least = least_factors(LIMIT)
    values = sequence(least)
    text = PROOF.read_text()
    for pos, (x, y) in enumerate(zip(values, unpack(text), strict=True), 1):
        if x != y:
            raise ValueError(f"At term {pos} got {x}, expected {y}")
    blocks = check_masks(text, values, least)
    if args.table:
        check_table(args.table, values)
    positions = {x: j for j, x in enumerate(values, 1)}
    if len(positions) != LENGTH or not all(i in positions for i in range(1, 311)):
        raise ValueError("A repeated value or a missing value through 310")
    primes = [p for p in range(11, 311) if least[p] == p]
    last = max(primes, key=positions.get)
    print(f"Matched {LENGTH:,} distinct terms and {blocks} boundaries")
    print(f"All values 1..310 occurred, with {len(primes)} primes in 11..310")
    print(f"Last required prime {last} at term {positions[last]:,}")
    if args.positions:
        for p in primes:
            print(p, positions[p])


if __name__ == "__main__":
    main()

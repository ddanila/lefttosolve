"""Read A231577 witnesses. Lean checks primality. The exponents need not be minimal."""

import argparse
from heapq import merge
from pathlib import Path
import re


DIRECTORY = Path(__file__).resolve().parents[2] / "proofs"
BASE = "OeisA231577.conjecture.R1.H2.R1.H2.R1."
EXCLUDED = {25291, 28348, 38891, 48568, 61943}
# @ErwinTxp's two certificates, upstream PRs 389634 and 389688.
FIRST_PAIR = {25291: 5106, 28348: 4874}
POS_OF = re.compile(r"OMA\.R_OeisA231577_conjecture_R1\.pos_of (\d+) (\d+) ")
INTERVALS = (
    ("H1.R2.H1", 20005, 40012),
    ("H1.R2.H2", 40013, 60000),
    ("H2.R1.H1.R1.H1", 60001, 68500),
    ("H2.R1.H1.R1.H2", 68501, 74847),
    ("H2.R1.H1.R1.H3", 74848, 75000),
    ("H2.R1.H1.R1.H4", 75001, 80000),
    ("H2.R1.H2", 80001, 100000),
)
BLOCK = re.compile(
    r"private def w(\d+) : PLift \(Valid (\d+) (\d+)\) := "
    r"extend (init\d*|w\d+) (\d+)\s+(0x[0-9a-f]+)"
)


class Reader:
    def __init__(self, value):
        self.word = value

    def take(self, width):
        value = self.word % (1 << width)
        self.word >>= width
        return value

    def skip_prime(self):
        tag = self.take(2)
        if tag == 0:
            self.take(self.take(6))
        elif tag == 1:
            for _ in range(self.take(4)):
                self.skip_prime()
                if self.take(1):
                    self.take(5)
            self.take(6)  # Lucas witness
        else:
            self.take(18)  # table offset and number of links
            self.skip_prime()


def interval(path, first, last):
    n = start = first
    previous = "init" if first == 80001 else f"init{first}"
    for index, lo, stop, parent, length, word in BLOCK.findall(path.read_text()):
        if n in EXCLUDED:
            n = start = n + 1
            previous = f"init{n}"
        if parent != previous or int(lo) != start or int(stop) != n + int(length):
            raise ValueError(f"Broken block before {n}")
        if any(n <= gap < int(stop) for gap in EXCLUDED) or int(stop) > last + 1:
            raise ValueError(f"Block outside the assigned range at {n}")
        previous = "w" + index
        reader = Reader(int(word, 16))
        while n < int(stop):
            x = reader.take(6)
            if x == 63:
                x = reader.take(12)
            if not 0 < x < n:
                raise ValueError(f"Invalid exponent at {n}")
            y = n - x
            p = 2 ** x + y * (y + 1) // 2
            if p >= 2 ** 34:
                reader.skip_prime()
            yield n, x, y, p
            n += 1
        if reader.word:
            raise ValueError(f"Unused bits in {previous}")
    if n != last + 1:
        raise ValueError(f"Block list stopped at {n - 1}")


def witnesses():
    for suffix, first, last in INTERVALS:
        yield from interval(DIRECTORY / f"{BASE}{suffix}.lean", first, last)


def exceptions():
    proof = DIRECTORY / f"{BASE}H3.R1.H2.lean"
    values = [(int(n), int(x)) for n, x in POS_OF.findall(proof.read_text())]
    if [n for n, x in values] != sorted(EXCLUDED - FIRST_PAIR.keys()):
        raise ValueError(f"Unexpected exceptional indices in {proof}")
    for n, x in (*FIRST_PAIR.items(), *values):
        if not 0 < x < n:
            raise ValueError(f"Invalid exponent at {n}")
        y = n - x
        yield n, x, y, 2 ** x + y * (y + 1) // 2


def all_witnesses():
    expected = 20005
    for row in merge(witnesses(), exceptions()):
        if row[0] != expected:
            raise ValueError(f"Expected {expected}, found {row[0]}")
        yield row
        expected += 1
    if expected != 100001:
        raise ValueError(f"Coverage stopped at {expected - 1}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--include-exceptions", action="store_true",
                        help="also read the five large witnesses from the separate branch")
    parser.add_argument("indices", type=int, nargs="*")
    args = parser.parse_args()
    requested = set(args.indices)
    if any(n < 20005 or n > 100000 for n in requested):
        parser.error("Use indices from 20005 through 100000.")
    if not args.include_exceptions and requested & EXCLUDED:
        parser.error("Use --include-exceptions for 25291, 28348, 38891, 48568 and 61943.")
    print("n", "x", "y", "prime", sep="\t")
    for row in all_witnesses() if args.include_exceptions else witnesses():
        if not requested or row[0] in requested:
            print(*row, sep="\t")

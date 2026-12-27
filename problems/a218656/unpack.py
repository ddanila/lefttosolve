"""Read the A218656 witnesses and check the coverage. Lean proves primality."""

from math import gcd, isqrt
from pathlib import Path
import re
import sys


DIRECTORY = Path(__file__).resolve().parents[2] / "proofs"
BASE = "OeisA218656.conjecture_4.R1.H2.R1."
INTERVALS = (
    ("H1.R1.H1", 500000, 500999, "prime"),
    ("H2.R1.H2.R1.H1", 500000, 500300, "odd"),
    ("H2.R1.H1.R1.H1", 500000, 500999, "even"),
)
BLOCK = re.compile(
    r"private def w(\d+) : PLift \(Valid (\d+) (\d+)\) := "
    r"extend (init\d+|w\d+) (\d+)\s+(0x[0-9a-f]+)"
)
ROW = re.compile(r"^\((0x[0-9a-f]+),0x[0-9a-f]+,(0x[0-9a-f]+)\),?$", re.M)


def is_prime(s):
    """Trial division for the small sum 2n+1."""
    return s > 1 and all(s % d for d in range(2, isqrt(s) + 1))


class Reader:
    def __init__(self, value):
        self.word = value

    def take(self, width):
        value = self.word % (1 << width)
        self.word >>= width
        return value

    def lucas_value(self):
        tag = self.take(2)
        if tag == 0:
            return self.take(self.take(6))
        if tag != 1:
            raise ValueError("Unexpected prime certificate tag")
        product = 1
        for _ in range(self.take(4)):
            q = self.lucas_value()
            product *= q ** (self.take(5) if self.take(1) else 1)
        self.take(6)  # Lucas witness
        return product + 1

    def chain(self, table, offset):
        if self.take(2) != 2 or self.take(12) != offset + 1:
            raise ValueError(f"Bad chain start at row {offset}")
        length = self.take(8)
        if table[offset] != (self.lucas_value(), 0):
            raise ValueError(f"Bad chain base at row {offset}")
        end = offset + length
        if not length or end >= len(table) or any(
            t == 0 for _, t in table[offset + 1:end + 1]
        ):
            raise ValueError(f"Bad chain length at row {offset}")
        return end + 1, table[end][0]


def interval(path, first, last, kind):
    text = path.read_text()
    table = [(int(p, 16), int(t, 16)) for p, t in ROW.findall(text)]
    n, offset, previous = first, 0, f"init{first}"
    for index, lo, end, parent, length, word in BLOCK.findall(text):
        stop = int(end)
        if parent != previous or int(lo) != first or stop != n + int(length):
            raise ValueError(f"Broken block before {n}")
        if not n < stop <= last + 1:
            raise ValueError(f"Bad block length at {n}")
        previous = "w" + index
        reader = Reader(int(word, 16))
        while n < stop:
            s = 2 * n + 1
            x, skip = divmod(reader.take(16), 2)
            prime = is_prime(s)
            if kind == "prime":
                wanted = prime
            elif kind == "odd":
                wanted = not prime and n % 2 == 1
            elif kind == "even":
                wanted = not prime and n % 2 == 0
            else:
                raise ValueError(f"Unknown branch {kind}")
            if bool(skip) == wanted:
                raise ValueError(f"Incorrect selection at {n}")
            if skip:
                if kind == "prime" and (not 1 < x < s or s % x):
                    raise ValueError(f"Bad divisor at {n}")
            else:
                if kind != "prime":
                    x = n - x
                y = s - x
                if not 1 <= x <= n or gcd(x, y) != 1:
                    raise ValueError(f"Bad summands at {n}")
                offset, p = reader.chain(table, offset)
                if p != x ** 16 + y ** 16:
                    raise ValueError(f"Bad chain endpoint at {n}")
                yield n, x, y, p
            n += 1
        if reader.word:
            raise ValueError(f"Unused bits in {previous}")
    if n != last + 1 or offset != len(table):
        raise ValueError(f"Incomplete coverage of {path.name}")


def witnesses():
    for suffix, first, last, kind in INTERVALS:
        yield from interval(DIRECTORY / f"{BASE}{suffix}.lean", first, last, kind)


if __name__ == "__main__":
    requested = set(map(int, sys.argv[1:]))
    rows = {}
    for row in witnesses():
        if row[0] in rows:
            raise ValueError(f"Repeated witness for {row[0]}")
        rows[row[0]] = row
    if not requested.issubset(rows):
        raise SystemExit("Outside the checked cases: " +
                         ", ".join(map(str, sorted(requested - rows.keys()))))
    print("n", "x", "y", "prime", sep="\t")
    for n in sorted(requested or rows):
        print(*rows[n], sep="\t")

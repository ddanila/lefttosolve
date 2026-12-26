"""Read the witnesses from the Lean file. Primality is checked by Lean."""

from pathlib import Path
import re
import sys


PROOF = (Path(__file__).resolve().parents[2] / "proofs" /
         "OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.lean")
BLOCK = re.compile(
    r"private def w(\d+) : PLift \(Valid 80001 (\d+)\) := "
    r"extend (init|w\d+) (\d+)\s+(0x[0-9a-f]+)"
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


def witnesses():
    n = 80001
    previous = "init"
    for index, stop, parent, length, word in BLOCK.findall(PROOF.read_text()):
        if parent != previous or int(stop) != n + int(length):
            raise ValueError(f"Broken block before {n}")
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
    if n != 100001:
        raise ValueError(f"Block list stopped at {n - 1}")


if __name__ == "__main__":
    requested = set(map(int, sys.argv[1:]))
    if any(n < 80001 or n > 100000 for n in requested):
        raise SystemExit("Arguments must be integers from 80001 through 100000.")
    print("n", "x", "y", "prime", sep="\t")
    for row in witnesses():
        if not requested or row[0] in requested:
            print(*row, sep="\t")

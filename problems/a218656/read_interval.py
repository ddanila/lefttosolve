"""Verify the A218656 witnesses for 102000 ≤ n < 130000 with Python integers."""

from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import re
import sys


DIRECTORY = Path(__file__).resolve().parents[2] / "proofs"
PREFIX = "OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1"
START = 102000
WIDTH = 3500
STOP = 130000
BLOCK = re.compile(
    r"^private theorem b(\d+) : Cov (\d+) (\d+) := done' "
    r"\[((?:0x[0-9a-f]+,)*0x[0-9a-f]+)\] \(by rfl\) \(by decide \+kernel\)$",
    re.MULTILINE,
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def small_primes():
    out = []
    for n in range(2, 10001):
        if all(n % p for p in out if p <= isqrt(n)):
            out.append(n)
    return out


SMALL = small_primes()


@lru_cache(maxsize=16384)
def base_prime(p):
    for q in SMALL:
        if q * q > p:
            return p > 1
        if p % q == 0:
            return False
    return True


class Certificate:
    """Read low bytes first. The most significant zero bytes are implicit."""

    def __init__(self, value):
        self.data = value
        self.nodes = 0

    def integer(self):
        value = 0
        for offset in range(0, 280, 7):
            self.data, byte = divmod(self.data, 256)
            value |= (byte & 127) << offset
            if byte < 128:
                return value
        raise ValueError("Unterminated integer")

    def verify(self, p, depth=0):
        """Apply the usual Pocklington criterion directly to each recorded base."""
        require(depth < 20 and 1 < p < 2**304, "Invalid prime or depth")
        if p <= 10**8:
            require(base_prime(p), "Composite base case")
            return

        self.nodes += 1
        header = self.integer()
        base = 2 + (header >> 6)
        payload = self.integer()
        exponent = self.integer() + 1 if header & 2 else 1
        tail = []
        for _ in range((header >> 2) & 15):
            token = self.integer()
            e = self.integer() + 2 if token & 1 else 1
            tail.append((token >> 1, e))
        require(all(1 < q < p and 1 <= e <= 304 for q, e in tail), "Bad factor")
        if header & 1:
            divisor = (payload + 1) * prod(q**e for q, e in tail)
            q, rem = divmod(p - 1, divisor)
            require(rem == 0, "Inexact implied factor")
        else:
            q = payload
        require(1 < q < p and 1 <= exponent <= 304, "Bad leading factor")
        factors = [(q, exponent), *tail]
        known = prod(r**j for r, j in factors)
        require((p - 1) % known == 0 and known**2 > p, "Insufficient evidence")
        require(pow(base, p - 1, p) == 1, "Failed Fermat condition")
        for r, _ in factors:
            require(gcd(pow(base, (p - 1) // r, p) - 1, p) == 1, "Failed gcd condition")
            self.verify(r, depth + 1)

    def witness(self, n):
        x = self.integer()
        require(1 <= x <= n, "Summand out of range")
        y = 2 * n + 1 - x
        self.verify(x**16 + y**16)
        require(self.data == 0, "Extra certificate data")
        return x


def section(j, directory=DIRECTORY):
    require(0 <= j < 8, "Interval out of range")
    suffix = f".H{j // 4 + 1}.R1.H{j % 4 + 1}"
    path = directory / f"{PREFIX}{suffix}.lean"
    source = path.read_text()
    start = n = START + j * WIDTH
    entries = {}
    for match in BLOCK.finditer(source):
        label, offset, length = map(int, match.groups()[:3])
        rows = match[4].split(",")
        require(label == offset == n and len(rows) == length, f"Bad block at {n}")
        for row in rows:
            certificate = Certificate(int(row, 16))
            try:
                x = certificate.witness(n)
            except ValueError as exc:
                raise ValueError(f"Bad certificate for n = {n}. {exc}") from exc
            entries[n] = (x, certificate.nodes)
            n += 1
    require(n == start + WIDTH, f"Incomplete coverage of interval {j + 1}")
    return entries


def main(args):
    targets = [int(arg) for arg in args]
    if any(n < START or n >= STOP for n in targets):
        raise SystemExit("Choose n from 102000 through 129999.")
    indices = sorted({(n - START) // WIDTH for n in targets}) if targets else range(8)
    entries = {}
    for j in indices:
        entries.update(section(j))
    if targets:
        for n in targets:
            x, count = entries[n]
            y = 2 * n + 1 - x
            print(f"n = {n}, x = {x}, y = {y}, p = {x**16 + y**16}, nodes = {count}")
    else:
        n = max(entries, key=lambda i: entries[i][0])
        print(f"Verified {len(entries)} sums from {min(entries)} through {max(entries)}.")
        print(f"Largest x = {entries[n][0]} at n = {n}.")
        print(f"Checked {sum(c for _, c in entries.values())} Pocklington nodes.")


if __name__ == "__main__":
    main(sys.argv[1:])

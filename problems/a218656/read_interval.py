"""Check the A218656 interval proofs and print selected witnesses, using Python integers."""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import re
import sys


DIRECTORY = Path(__file__).resolve().parents[2] / "proofs"
PREFIX = "OeisA218656.conjecture_4.R1.H1.R1.H4.R1"
# @survexman's first proof at each of the two branches. The cited revision is in README.md.
UPSTREAM = {
    100000: "e7b1acd4b171331669563b8309bb4f310ad7f2a8cfe5762d5304f0d7aa5e0427",
    200000: "cd7b3e222c12c2cdf0302b70627447f7fda38f850e65141964d68ee0e6697484",
}
BLOCK = re.compile(
    r"^private theorem b(\d+) : Cov (\d+) (\d+) := done' "
    r"\[((?:0x[0-9a-f]+,)*0x[0-9a-f]+)\] \(by rfl\) \(by decide \+kernel\)$",
    re.MULTILINE,
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Interval:
    """Four proof files per split. Each width counts witnesses per file."""

    branch: int
    step: int
    start: int
    widths: tuple[int, ...]

    @property
    def stop(self):
        return self.start + 4 * sum(self.widths)

    def spans(self):
        offset = self.start
        parent = f"{PREFIX}.H{self.branch}.R1.H{self.step}.R1"
        for group, width in enumerate(self.widths, 1):
            split = parent if len(self.widths) == 1 else f"{parent}.H{group}.R1"
            for part in range(1, 5):
                yield offset, offset + width, f"{split}.H{part}.lean"
                offset += width


RANGES = (
    Interval(1, 2, 102000, (3500, 3500)),
    Interval(1, 3, 130000, (3750, 3750)),
    Interval(1, 4, 160000, (10000,)),
    Interval(2, 2, 202000, (7000,)),
    Interval(2, 3, 230000, (7500,)),
    Interval(2, 4, 260000, (10000,)),
)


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


def section(interval, j, directory=DIRECTORY):
    require(0 <= j < 4 * len(interval.widths), "Interval out of range")
    start, stop, filename = tuple(interval.spans())[j]
    source = (directory / filename).read_text()
    return decode_blocks(source, start, stop)


def decode_blocks(source, start, stop):
    """Check all records from start up to, but excluding, stop."""
    n = start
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
    require(n == stop, f"Incomplete interval [{start}, {stop})")
    return entries


def main(args):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first-proof", type=Path, help="also check the upstream proof for 100000–101999")
    parser.add_argument("--second-proof", type=Path, help="also check the upstream proof for 200000–201999")
    parser.add_argument("indices", nargs="*", type=int, help="print witnesses at these indices")
    opts = parser.parse_args(args)
    targets = opts.indices
    entries = {}
    paths = {100000: opts.first_proof, 200000: opts.second_proof}
    previous = 100000
    spans = []
    for interval in RANGES:
        if previous in UPSTREAM:
            proof = paths[previous]
            start = previous
            previous += 2000
            if proof is not None:
                data = proof.read_bytes()
                require(sha256(data).hexdigest() == UPSTREAM[start], "Unexpected upstream proof")
                entries.update(decode_blocks(data.decode(), start, previous))
                spans.append((start, previous))
                if not targets:
                    print(f"Verified 2000 upstream sums from {start} through {previous - 1}.")
        require(interval.start == previous, "Gap or overlap between intervals")
        spans.append((interval.start, interval.stop))
        previous = interval.stop
        for j, (lo, hi, _) in enumerate(interval.spans()):
            if not targets or any(lo <= n < hi for n in targets):
                entries.update(section(interval, j))
    if targets:
        for n in targets:
            if n not in entries:
                raise SystemExit(f"No interval certificate for n = {n}.")
        for n in targets:
            x, count = entries[n]
            y = 2 * n + 1 - x
            print(f"n = {n}, x = {x}, y = {y}, p = {x**16 + y**16}, nodes = {count}")
    else:
        for interval in RANGES:
            print(f"Verified {interval.stop - interval.start} sums "
                  f"from {interval.start} through {interval.stop - 1}.")
        require(len(entries) == sum(hi - lo for lo, hi in spans), "Incorrect witness count")
        if len(entries) == max(entries) - min(entries) + 1:
            print(f"Verified {len(entries)} consecutive sums from {min(entries)} through {max(entries)}.")
        else:
            print(f"Verified {len(entries)} sums across the intervals listed above.")
        n = max(entries, key=lambda i: entries[i][0])
        print(f"Largest x = {entries[n][0]} at n = {n}.")
        print(f"Checked {sum(c for _, c in entries.values())} Pocklington nodes.")


if __name__ == "__main__":
    main(sys.argv[1:])

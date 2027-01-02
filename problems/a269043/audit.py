"""Cross-check A269043, independently of the Lean proof. Requires NumPy."""
import argparse
import hashlib
import subprocess
from math import isqrt
from pathlib import Path

import numpy as np


LINK = "https://oeis.org/A269043/b269043.txt"
SHA256 = "21d3caf019e6dc0b096580485d6df0db3a5e696dee92e46c7dca88690d7133fb"


def sieve(limit):
    a = np.ones(limit + 1, dtype=bool)
    a[:2] = False
    for i in range(2, isqrt(limit) + 1):
        if a[i]:
            a[i * i::i] = False
    return np.concatenate((np.array([0]), np.flatnonzero(a)))


def counts(p, n):
    sums = p[n + 1:2 * n] + p[n - 1:0:-1]
    _, sizes = np.unique(sums, return_counts=True)
    return (int((sizes >= 2).sum()), int((sizes * (sizes - 1) // 2).sum()),
            int(sizes.max(initial=0)))


def first(p, stop):
    # The unresolved centers form a decreasing set. Compare the next
    # value to all previous values there, retaining its exact offset.
    m = np.arange(4, stop + 1)
    first_hits = {}
    for k in range(2, 52):
        if (m <= k).any():
            raise ValueError(f"No valid collision for n = {m.min()}")
        cur = p[m + k] + p[m - k]
        hit = np.zeros(len(m), dtype=bool)
        for j in range(1, k):
            hit |= p[m + j] + p[m - j] == cur
        if hit.any():
            first_hits[k] = m[hit]
        m = m[~hit]
        if len(m) == 0:
            break
    if len(m):
        raise ValueError(f"Unresolved centers start with {m.min()}")
    if sum(map(len, first_hits.values())) != stop - 3:
        raise ValueError("Unexpected number of centers")
    k = max(first_hits)
    print(f"n=4..{stop}  largest first repeat at k={k} for n={first_hits[k].tolist()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="use a local copy of the OEIS b-file")
    args = parser.parse_args()
    buf = args.table.read_bytes() if args.table else subprocess.check_output(
        ["curl", "--fail", "--silent", "--show-error", "--location", "--max-time", "30", LINK])
    if hashlib.sha256(buf).hexdigest() != SHA256:
        raise ValueError("OEIS input changed, review before comparing")
    p = sieve(33_000_000)
    if len(p) < 2_000_000 or p[1] != 2:
        raise ValueError("Not enough primes")
    data = [list(map(int, row.split())) for row in buf.splitlines()]
    if data != [[n, counts(p, n)[0]] for n in range(1, 1001)]:
        raise ValueError("Mismatch with the OEIS table")
    print("Matched all 1000 published values.")
    first(p, 999_999)
    print("n  repeated-values  unordered-pairs  largest-multiplicity")
    for n in (13, 100, 1000, 10000, 100000, 1000000):
        print(n, *counts(p, n))


if __name__ == "__main__":
    main()

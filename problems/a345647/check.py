"""Cross-check the small endpoints with independent sieving and set operations."""

import math
from pathlib import Path
import subprocess
import sys


def expect(yes, message):
    if not yes:
        raise ValueError(message)


def reference(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    primes = [i for i in range(2, limit+1) if prime[i]]
    expect(primes[-1] == limit, "bad reference endpoint")
    # Mark multiples of primes above the small-prime cutoff directly.
    smooth = bytearray(b"\1") * (limit + 1)
    for p in primes:
        if p > 512:
            smooth[p::p] = bytes(limit//p)
    widths = [v-u for u, v in zip(primes, primes[1:])]
    wide = max(widths)
    counts = [sum(smooth[u+1:v]) for u, v in zip(primes, primes[1:])]
    return dict(penultimate=primes[-2], last_prime=limit, prime_count=len(primes),
                nonempty_gaps=len(primes)-2, composites=limit-1-len(primes),
                max_gap=wide, after=primes[widths.index(wide)], smooth_composites=sum(counts),
                max_in_gap=max(counts), multiple=sum(t >= 2 for t in counts))


def test(exe):
    for limit in [3, 5, 17, 509, 521, 1009, 2097143, 2097169, 10000019]:
        fields = subprocess.check_output([exe, str(limit)], text=True).split()
        got = dict(zip(fields[::2], map(int, fields[1::2]), strict=True))
        moved = got.pop("reassignments")
        expect(got == reference(limit), f"different counts at {limit}")
        if limit > 1000:
            expect(moved > 0, "expected reassignments")
    for limit in [0, 2, 4, 512, 2097152, 19236701652]:
        result = subprocess.run([exe, str(limit)], text=True, capture_output=True)
        expect(result.returncode == 1 and not result.stdout, "accepted invalid endpoint")
    print("Nine prime endpoints agree including a gap across blocks. Six invalid bounds rejected.")


if __name__ == "__main__":
    test(Path(sys.argv[1]).resolve())

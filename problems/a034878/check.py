"""Cross-check the factorial tables and search directly with prime valuations."""

from hashlib import sha256
from math import factorial
from pathlib import Path
import sys


def table(base, seq, expected):
    data = (base / f"b{seq}.txt").read_bytes()
    assert sha256(data).hexdigest() == expected
    values = []
    for line in data.decode().splitlines():
        if line.strip() and not line.startswith("#"):
            n, v = map(int, line.split())
            assert n == len(values) + 1
            values.append(v)
    return values


def products(limit):
    values = {1}
    i = 2
    while (base := factorial(i)) <= limit:
        power = base
        previous = sorted(values)
        while power <= limit:
            for a in previous:
                if power * a > limit:
                    break
                values.add(power * a)
            power *= base
        i += 1
    return sorted(values)


def direct(limit):
    """Enumerate all sorted lists for every factorial with a gap of at least two."""
    fac = [factorial(i) for i in range(limit + 1)]
    primes = [i for i in range(2, limit + 1) if all(i % a for a in range(2, i))]
    largest = [max((p for p in primes if p <= i), default=1) for i in range(limit + 1)]

    # Check the pruning inequality exactly on every permissible index.
    for a in range(2, limit + 1):
        p = largest[a]
        assert a < 2 * p and (fac[a] // p) % p != 0
        assert (fac[a] & -fac[a]).bit_length() - 1 >= p - p.bit_count()

    def split(r, m):
        if r == 1:
            yield ()
            return
        high = max((p for p in primes if r % p == 0), default=0)
        assert high >= 2
        # The next index must cover the largest remaining prime. Repeated
        # occurrences of that prime cost at least this many factors of 2.
        v = 0
        q = r
        while q % high == 0:
            q //= high
            v += 1
        v2 = (r & -r).bit_length() - 1
        if high > m or v * (high - high.bit_count()) > v2:
            return
        for a in range(high, m + 1):
            if largest[a] > high:
                break
            q, rem = divmod(r, fac[a])
            if rem:
                break
            for rest in split(q, a):
                yield (a, *rest)

    return [(n, t) for n in range(2, limit + 1) for t in split(fac[n], n - 2)]


def check(base):
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    small = table(base, "034878", "94f10fba870ff922bd4f9a4964286276be37ce3ab9b643ba33f0919d2e2b679f")
    jp = table(base, "001013", "e42320e4f4852e463183cf132ccfbc12e2865660093de87d0568f2ddf0eb478f")
    assert len(small) == 223 and len(jp) == 10000
    assert products(jp[-1]) == jp
    assert sorted({a for a in jp if a <= small[-1]} - {2} | {9, 10}) == small
    assert direct(256) == [
        (9, (7, 3, 3, 2)), (10, (7, 5, 3)), (10, (7, 6)), (16, (14, 5, 2))
    ]
    print(f"{len(jp)} Jordan–Pólya numbers, {len(small)} terms of A034878, four gap identities to 256.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))

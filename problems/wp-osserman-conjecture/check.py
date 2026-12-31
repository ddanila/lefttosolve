"""Audit the reduced spectrum cases and determinant conventions in the two sources."""

import hashlib
import sys
from pathlib import Path


def partitions(size, bound):
    if not size:
        yield ()
    for head in range(1, min(size, bound) + 1):
        for rest in partitions(size - head, head):
            yield (head,) + rest


def cases():
    parts = set(partitions(15, 15))
    assert len(parts) == 176
    remaining = {p for p in parts if 7 in p or 8 in p}
    two = {(8, 7)}
    three = {(7, 7, 1), (8, 6, 1), (8, 5, 2), (7, 6, 2)}
    listed = {
        (7, 6, 1, 1), (8, 5, 1, 1), (7, 5, 2, 1), (8, 4, 2, 1),
        (7, 5, 1, 1, 1), (8, 4, 1, 1, 1),
    }
    small = {p for p in remaining if p[1] <= 2}
    # Section 12.1 gives this list after Theorems C, E and F.
    poles = {
        (8, 4, 3), (8, 3, 3, 1), (8, 3, 2, 2), (8, 3, 2, 1, 1), (8, 3, 1, 1, 1, 1),
        (7, 5, 3), (7, 4, 4), (7, 4, 3, 1), (7, 4, 2, 2), (7, 4, 2, 1, 1),
        (7, 4, 1, 1, 1, 1), (7, 3, 3, 2), (7, 3, 3, 1, 1), (7, 3, 2, 2, 1),
        (7, 3, 2, 1, 1, 1), (7, 3, 1, 1, 1, 1, 1),
    }
    groups = (two, three, listed, small, poles)
    assert [len(g) for g in groups] == [1, 4, 6, 9, 16]
    assert set.union(*groups) == remaining and len(remaining) == 36
    assert {15 - p[0] for p in poles} == {7, 8}
    print("176 partitions, 36 exceptional, 20 in C/E/F, 16 in Section 12")


def evaluate(c, z):
    return sum(a * z ** i for i, a in enumerate(c))


def test_spectra():
    # Build the characteristic polynomials in low-to-high order. Include
    # zero curvature in both the flat case and mixed spectra.
    count = 0
    for n in (2, 4, 16):
        for neg in range(n):
            for pos in range(n - neg):
                roots = [-1] * neg + [1] * pos + [0] * (n - 1 - neg - pos)
                full = [1]
                for r in [0] + roots:
                    full = [a - r * b for a, b in zip([0] + full, full + [0])]
                assert full[0] == 0 and len(full) == n + 1
                reduced = full[1:]
                for z in range(n + 1):
                    assert evaluate(reduced, z) == (z + 1) ** neg * (z - 1) ** pos * z ** (n - 1 - neg - pos)
                assert min(i for i, a in enumerate(reduced) if a) == roots.count(0)
                count += 1
    print(f"{count} reduced polynomials, including all three flat cases")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    base = Path(sys.argv[1])
    for name, digest in (
        ("work.pdf", "6708843b00772000ea469b004b9459ef1ee698e234a36b046c1d3050a897d367"),
        ("earlier.pdf", "cc9da8ec7009dc0ddf2235364028f65fd66edc2128a600ba83ce801a68f4968a"),
    ):
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == digest, name
    data = (base / "live.lean").read_bytes()
    blob = b"blob %d\0" % len(data) + data
    assert hashlib.sha1(blob).hexdigest() == "d8a5d9a79e834d130a4d992c92fd9acb6a2f9ae2"
    cases()
    test_spectra()

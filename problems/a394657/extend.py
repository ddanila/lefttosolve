"""Generate candidate data for the larger A394657 proof. Lean verifies all bits."""

from math import isqrt
from pathlib import Path

N = 2_000_001


def candidates():
    prime = bytearray([1]) * N
    prime[:2] = bytes(2)
    for d in range(2, isqrt(N) + 1):
        if prime[d]:
            prime[d*d::d] = bytes(len(prime[d*d::d]))
    gaps = sorted(2**a * 3**b for a in range(N.bit_length()) for b in range(N.bit_length())
                  if 2**a * 3**b < N)
    last = 2
    terms = [last]
    while True:
        jump = next((d for d in gaps if last + d < N and prime[last + d]), None)
        if jump is None:
            break
        last += jump
        terms.append(last)
    assert len(terms) == 63212 and terms[-1] == 1999733

    bits = bytearray((N+7) // 8)
    for p in terms:
        bits[p // 8] |= 1 << (p % 8)
    g = int.from_bytes(bits, "little")
    targets = 4 * ((1 << (N-1)) - 1) // 3 - 20  # bits 6, 8, ..., 2,000,000
    assert targets.bit_count() == 999998
    small = []
    for p in terms:
        new = targets & (g << p)
        if new:
            small.append(p)
            targets ^= new
            if not targets:
                break
    assert not targets and len(small) == 904 and small[-1] == 11681
    assert new == 1 << (2 * 621821)
    assert 2 * 621821 - 11681 == 1231961 and 1231961 in terms
    return hex(g), str(small)


def build():
    source = Path(__file__).with_name("Extended.lean.in").read_text()
    g, small = candidates()
    assert source.count("__G__") == source.count("__C__") == 1
    return source.replace("__G__", g).replace("__C__", small)


if __name__ == "__main__":
    print(build(), end="")

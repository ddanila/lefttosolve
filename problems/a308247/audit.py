"""Check the positive-gap character choices and lift tables independently of Lean."""

import re
import sys
from pathlib import Path

GAP = 186_323_681
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def characters(text, modulus):
    rows = re.findall(
        r"^  ⟨(\d+), (\d+), (0x[\da-f]+), (0x[\da-f]+), "
        r"(0x[\da-f]+)⟩, (true|false), (true|false)⟩$",
        text,
        re.MULTILINE,
    )
    assert tuple(int(r[0]) for r in rows) == PRIMES
    for p, omit, flags, positive, negative, x, y in rows:
        assert p == omit
        p = int(p)
        assert modulus % p == 0 and GAP % p != 0
        squares = {i**2 % p for i in range(1, p)}
        others = set(range(1, p)) - squares
        assert int(positive, 16) == sum(1 << i for i in squares)
        assert int(negative, 16) == sum(1 << i for i in others)
        assert int(flags, 16) == sum(1 << q for q in PRIMES if q % p in others)
        assert (x == "true") == (GAP % p in others)
        assert (y == "true") == (-GAP % p in others)


def test_lifts(fields, k, m, modulus):
    q, h, t, g, one, two, side, tags, bits = (int(s, 0) for s in fields.split(", "))
    assert h > 0 and q > 1 and modulus % q == 0 and pow(g, m, q) == 1
    for p in PRIMES:
        digit = 1 if one >> p & 1 else 2 if two >> p & 1 else 0
        assert digit < m
        if p != t:
            assert pow(p, k * h + 1, q) == p * pow(g, digit, q) % q
            if t:
                assert t * (pow(p, k, q) - 1) % q == 0
    if not side:
        assert t == 0 and GAP % q == 0
        return 0
    if t:
        assert h == 1 and q % t == 0 and pow(t, k + 1, q) == 0 and GAP % q

    def tag(a):
        u = a % side if tags == 0 else (tags >> (8 * a)) & 255
        assert 0 <= u < side
        return u

    def entries(z):
        # z is a final residue. Collect every possible (base residue tag, digit).
        if t and z % t == 0:
            if z:
                return [(tag(z), 0)]
            return [(tag(u), i) for u in range(0, q, t) for i in range(m)]
        return [(tag(pow(z, h, q) * pow(g, m - i, q) % q), i) for i in range(m)]

    required = 0
    for y in range(q):
        for u, i in entries((y + GAP) % q):
            for v, j in entries(y):
                bit = (u * side + v) * m**2 + i + m * j
                assert (bits >> bit) & 1, (q, u, v, i, j)
                required += 1
    return required


def audit(file):
    text = file.read_text()
    data = re.search(r"def data : Data := ⟨\[(.*?)\], (\d+),\s+(\d+)⟩", text)
    assert tuple(map(int, data[1].split(", "))) == PRIMES and int(data[2]) == GAP
    modulus = int(data[3])
    assert modulus > GAP and modulus % 16 == 0
    assert modulus % 293 == GAP % 293 == 0
    characters(text, modulus)
    rules = re.findall(r"^def t(\d+)_\d+ : Rule := ⟨(.*?)⟩$", text, re.MULTILINE)
    assert len(rules) == 91
    total = 0
    for period, row in rules:
        radix = 3 if period == "6" else 2
        total += test_lifts(row, int(period) // radix, radix, modulus)
    print(f"{len(PRIMES)} characters, {len(rules)} rules, {total} required entries")
    print(f"Modulus {modulus}")
    return rules


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are enabled")
    audit(Path(sys.argv[1]))

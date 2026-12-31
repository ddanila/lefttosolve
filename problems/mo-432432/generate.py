"""Emit Lean certificates for both signs under the 2^84 bound in MO 432432."""
import math


def primes(limit):
    flag = bytearray(b'\1') * (limit + 1)
    for p in range(2, limit + 1):
        if flag[p]:
            flag[p*p::p] = bytes(len(range(p*p, limit + 1, p)))
            yield p


PRIMES = tuple(primes(4096))
PRODUCT = math.prod(PRIMES)
LIMIT = 3 * 2**28
BLOCK = 384


def witness(t, sign):
    if t > 2**28 or t <= 25:
        return 0
    z = sign*t - 1
    v = abs(z**3 + 1)
    u = (z*z - z + 1) // (3 if t % 3 == 0 else 1)
    d = next((p for p in PRIMES if u % p == 0 and u % (p*p) != 0), None)
    if d is None:
        # Keep the cofactor after removing every small prime power.
        d = u // math.gcd(u, pow(PRODUCT, 56, u))
        assert d > 4096
    assert math.gcd(d, v // d) == 1 and v % d == 0
    w = math.isqrt(d)
    lo, hi = 0, 420000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 <= d:
            lo = mid
        else:
            hi = mid
    assert lo**3 < d < (lo+1)**3 and w**2 < d < (w+1)**2
    assert d < 2**57 and w < 2**29 and lo < 2**19
    if d < 4096:
        assert w < 64 and lo < 16
        return 1 + (d << 2) + (w << 14) + (lo << 20)
    return 3 + (d << 2) + (w << 59) + (lo << 88)


def prefix(code, data):
    bits = 1 if not code else 24 if code % 4 == 1 else 107
    assert code < 1 << bits
    return (data << bits) + code


def emit_block(b, start, k):
    data = 0
    for a in range(start+1, start+k+1):
        m = a*a*b**3
        t = m // 3 if m % 3 == 0 else m
        data = prefix(witness(t, 1), prefix(witness(t, -1), data))
    name = f"block_{b}_{start}"
    print("set_option maxHeartbeats 3200000 in\nset_option maxRecDepth 8192 in")
    print(f"theorem {name} : Band {b} {start} {start+k} := "
          f"band {b} {start} {k} 0x{data:x} (by decide +kernel)")
    return name


def compose(trees, op):
    if len(trees) == 1:
        return trees[0]
    half = len(trees) // 2
    return f"({op} {compose(trees[:half], op)} {compose(trees[half:], op)})"


def main():
    print("namespace CubicNeighbour")
    rows = []
    for b in range(1, 931):
        a = math.isqrt(LIMIT // b**3)
        blocks = [emit_block(b, i, min(BLOCK, a-i)) for i in range(0, a, BLOCK)]
        print(f"theorem row_{b} : Rows {b-1} {b} := single {compose(blocks, 'join')} (by decide)")
        rows.append(f"row_{b}")
    print("set_option maxHeartbeats 3200000 in")
    print("theorem checked_rows : Rows 0 930 :=")
    print(compose(rows, "appendRows"))
    print("theorem using_height (h : Height) : type_of% @OMA.S_mo_432432.main := finish h checked_rows")
    print("theorem finite_signed : FiniteCheck := finite_of_rows checked_rows")
    print("#print axioms finite_signed")
    print("#print axioms checked_rows\n#print axioms using_height\nend CubicNeighbour")


if __name__ == "__main__":
    main()

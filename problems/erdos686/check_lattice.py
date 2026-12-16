"""Cross-check lattice boxes and witnesses against direct enumeration."""
from lattice import points, root_upper, scan
from math import comb

bits = 8
scale = 1 << (2*bits)
for ratio in (4, 12, 25):
    for k in range(3, 13):
        root = root_upper(ratio, k, scale)
        assert (root-1)**k < ratio*scale**k <= root**k
        for power in range(k.bit_length()-1, bits):
            n = 1 << power
            expected = {(x, y) for x in range(n, 2*n)
                        for y in range(-100, 6*n+1)
                        if 0 <= n*(root*x-scale*y) <= (12*k+2)*scale}
            actual = list(points(k, n, scale, root))
            assert len(actual) == len(expected) and set(actual) == expected
        direct = {(a, b) for a in range(k, 1 << bits) if 2*a-k+1 < 1 << bits
                  for b in range(a+k, 3*(1 << bits))
                  if comb(b, k) == ratio*comb(a, k)}
        assert set(scan(ratio, k, bits)) == direct
assert (5, 10) in set(scan(12, 3, bits))
print('All box and witness comparisons passed.')

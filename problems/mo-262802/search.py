"""Enumerate nonprimitive MO 262802 solutions using the proved exponent parameters."""

from math import gcd


def search(limit):
    """Yield (x, z, b, c) for all nonprimitive solutions with x <= limit."""
    for h in range(2, limit + 1):
        B, g = 1, h
        while g <= limit:
            for x in range(g, limit + 1, g):
                # exponent_parameters gives h^(B+E) | x+z, and z <= x^2.
                E, modulus = 1, g * h
                while modulus <= x + x*x:
                    if gcd(B, E) == 1:
                        for d in range(1, (B + E - 1) // E + 1):
                            b, c = B*d, (B+E)*d
                            target = x**(b+c)
                            # absolute_window fixes z as the first integer
                            # whose c-th power exceeds target. Search only
                            # the progression z = i * modulus - x.
                            lo = (2*x) // modulus
                            hi = (x + x*x) // modulus
                            while hi - lo > 1:
                                mid = (lo + hi) // 2
                                if (mid*modulus - x)**c <= target:
                                    lo = mid
                                else:
                                    hi = mid
                            z = hi*modulus - x
                            if (z > x and gcd(x, z) == g
                                    and z**c == target + (x+z)**b):
                                yield x, z, b, c
                    E, modulus = E + 1, modulus * h
            B, g = B + 1, g * h


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, help="inclusive upper bound on x")
    for solution in search(parser.parse_args().limit):
        print(*solution)

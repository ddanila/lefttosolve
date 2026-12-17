"""Compare the necessary jump count with 29 actual blocks. Requires GNU factor."""
from math import gcd, isqrt
from subprocess import check_output


def factors(d):
    return list(map(int, check_output(["factor", str(d)]).split()[1:]))


def block(s):
    a, n, jumps = 4*s + 3, s + 1, 0
    while a:
        # The candidate is constant until the next nonunit gcd.
        primes = factors(4*a + 4*n + 3)
        skip = min(a % p for p in primes)
        n += skip
        a -= skip
        if not a:
            break
        g = gcd(a, 4*n + 3)
        assert g > 1
        jumps += 1
        n += 1
        a -= g
    assert factors(4*n + 3) == [4*n + 3]
    b = isqrt(20*s + 19) + 1
    threshold = ((4*n + 3 + 5*b + 3) // (10*b + 8)).bit_length()
    return n, jumps, threshold


if __name__ == "__main__":
    start, excluded = 2, 0
    for i in range(29):
        end, count, minimum = block(start)
        print(i, start, end, count, minimum)
        excluded += count < minimum
        start = end
    assert excluded == 21 and start == 451879284799795133224

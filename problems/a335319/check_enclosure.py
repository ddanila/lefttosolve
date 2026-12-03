"""Check the A335319.R1 H2 enclosure using rational arithmetic."""
from fractions import Fraction
from math import comb, factorial, isqrt, prod
from pathlib import Path
import re
import sys

SCALE = 10**150
CUTOFF = 128
ORDER = 64


def bernoulli_numbers(order):
    values = [Fraction(1)]
    for n in range(1, order + 1):
        values.append(-sum(comb(n + 1, k) * values[k] for k in range(n)) / (n + 1))
    return values


def zeta_interval(s, bernoulli):
    n = CUTOFF
    value = sum(Fraction(1, k**s) for k in range(1, n))
    value += Fraction(1, (s - 1) * n**(s - 1)) + Fraction(1, 2 * n**s)
    rising = 1
    for j in range(1, ORDER + 1):
        rising *= prod(range(s + max(0, 2*j - 3), s + 2*j - 1))
        term = bernoulli[2*j] * rising / (factorial(2*j) * n**(s + 2*j - 1))
        value += term
    # The periodic B_(2*ORDER) is bounded by the absolute Bernoulli number.
    error = abs(term)
    return value - error, value + error


def outward(lo, hi):
    return int(lo * SCALE // 1), -int((-hi) * SCALE // 1)


def multiply(a, b):
    return a[0]*b[0] // SCALE, -(-a[1]*b[1] // SCALE)


def power(a, exponent):
    assert a[0] > 0
    if exponent < 0:
        a = SCALE*SCALE // a[1], -(-SCALE*SCALE // a[0])
        exponent = -exponent
    result = SCALE, SCALE
    while exponent:
        if exponent % 2:
            result = multiply(result, a)
        a = multiply(a, a)
        exponent //= 2
    return result


def main():
    source = Path(sys.argv[1]).read_text()
    exponents = [int(x) for x in re.search(r'exponents : List ℤ := \[([^\]]+)\]', source)[1].split(',')]
    target = int(re.search(r'approx - \((\d+):ℝ\)/10\^100', source)[1])
    primes = [p for p in range(2, CUTOFF)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    bernoulli = bernoulli_numbers(2 * ORDER)
    local = prod(1 + Fraction(p, (p-1)**2 * (p+1)) for p in primes)
    interval = outward(local, local)
    for s, exponent in enumerate(exponents):
        if not exponent:
            continue
        lo, hi = zeta_interval(s, bernoulli)
        remove_small_primes = prod(1 - Fraction(1, p**s) for p in primes)
        interval = multiply(interval, power(outward(lo * remove_small_primes,
                                                     hi * remove_small_primes), exponent))
    unit = SCALE // 10**100
    assert (target - 1) * unit <= interval[0] <= interval[1] <= (target + 1) * unit
    print("Enclosure satisfies H2.")
    print("Width in units of 10^-150:", interval[1] - interval[0])


if __name__ == "__main__":
    main()

"""Check the A335319.R1 H2 enclosure using rational arithmetic."""
from fractions import Fraction
from math import comb, isqrt, prod
from pathlib import Path
import re
import sys

SCALE = 10**150
CUTOFF = 128
ETA_TERMS = 380


def eta_weights():
    # Coefficients of sum_{j < ETA_TERMS} (1-x)^j / 2^(j+1),
    # multiplied by 2^ETA_TERMS.
    weights = [0] * ETA_TERMS
    for j in range(ETA_TERMS):
        scale = 1 << (ETA_TERMS - 1 - j)
        for k in range(j + 1):
            weights[k] += scale * (-1)**k * comb(j, k)
    return weights


def zeta_interval(s, weights):
    eta = sum(Fraction(w, k**s) for k, w in enumerate(weights, 1))
    # The normalized scaled remainder is between zero and one.
    divisor = (1 << ETA_TERMS) * (1 - Fraction(2, 2**s))
    return eta / divisor, (eta + 1) / divisor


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
    weights = eta_weights()
    local = prod(1 + Fraction(p, (p-1)**2 * (p+1)) for p in primes)
    interval = outward(local, local)
    for s, exponent in enumerate(exponents):
        if not exponent:
            continue
        lo, hi = zeta_interval(s, weights)
        remove_small_primes = prod(1 - Fraction(1, p**s) for p in primes)
        interval = multiply(interval, power(outward(lo * remove_small_primes,
                                                     hi * remove_small_primes), exponent))
    unit = SCALE // 10**100
    assert (target - 1) * unit <= interval[0] <= interval[1] <= (target + 1) * unit
    print("Enclosure satisfies H2.")
    print("Width in units of 10^-150:", interval[1] - interval[0])


if __name__ == "__main__":
    main()

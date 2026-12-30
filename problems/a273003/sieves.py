#!/usr/bin/env python3
"""Independent integer replay of the leading and trailing word exclusions in A273003."""
from hashlib import sha256
from itertools import combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
import re
import sys
import zipfile

from check import ARCHIVE


def log_bounds(precision):
    """Return rigorous lower and upper bounds on S times the natural log."""
    scale = 1 << precision
    terms = (precision + 2) // 3

    def residual(x, a):
        # a <= x <= 2a. ln(x/a) = 2 atanh((x-a)/(x+a)).
        # y <= 1/3. The remaining tail times S is at most
        # 2*S*(1/3)^(2*terms+1)/(1-1/9) <= 3*S/(4*9^terms) < 1.
        assert 0 < a <= x <= 2*a
        y = scale * (x-a) // (x+a)
        sq = y*y // scale
        part, power = 0, y
        for j in range(terms):
            part += power // (2*j+1)
            power = power * sq // scale
        # For true Y and computed y, S*Y-y < 1 and S*Y^2-sq < 2.
        # Multiplication by sq/S <= 1/9 keeps every error in the
        # scaled odd power below 4 by induction (4/9 + 2 + 1 < 4).
        # Each divided term therefore loses < 5 before doubling.
        return 2*part, 2*part + 10*terms + 1

    lo, hi = residual(2, 1)

    def logarithm(n):
        k = n.bit_length() - 1
        a, b = residual(n, 1 << k)
        return a + k*lo, b + k*hi

    root = isqrt(5*scale*scale)
    phi_lo = residual(scale + root, 2*scale)[0]
    phi_hi = residual(scale + root + 1, 2*scale)[1]
    return logarithm, (phi_lo, phi_hi)


def leading(e, k, w, p, q, inv):
    bound = 10**e
    assert q >= bound and p*inv % q == 1
    log, (phi_lo, phi_hi) = log_bounds((2*q*bound).bit_length() + 64)
    ten_lo, ten_hi = log(10)
    assert 2*bound*q*phi_hi <= (2*bound*p+1)*ten_lo
    assert 2*bound*q*phi_lo >= (2*bound*p-1)*ten_hi
    # Extra precision for the rotation is unnecessary for individual words.
    log, _ = log_bounds(q.bit_length() + 50)
    ten_lo, ten_hi = log(10)
    five_lo, five_hi = log(5)
    words = tested = 0
    for ds in combinations_with_replacement('9876543210'[:k], w):
        initial = int(''.join(ds))
        # Bound 2*z by q*log10(5*(P-1)^2) - 1 and q*log10(5*(P+2)^2) + 1.
        low = q*(five_lo+2*log(initial-1)[0]) - ten_hi
        high = q*(five_hi+2*log(initial+2)[1]) + ten_lo
        first = -((-low) // (2*ten_hi))
        last = high // (2*ten_lo)
        for z in range(first, last+1):
            n = z*inv % q
            assert not 500 <= n < bound, (k, initial, n)
            tested += 1
        words += 1
    assert words == comb(w+k-1, k-1)
    return words, tested


def fib_pair(n, modulus):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c = (a*(2*b-a)) % modulus
        d = (a*a+b*b) % modulus
        a, b = (c, d) if bit == '0' else (d, (c+d) % modulus)
    return a, b


def trailing(e, k, w):
    # Keep indices modulo the period. Lift one place at a time with the
    # addition formulas, without the paper's halfway congruence or its tables.
    bound, modulus = 10**e, 10**w
    assert 15*10**(w-1) >= bound  # Only the least index in a terminal class can qualify.
    stages = []
    for j in range(3, w):
        unit = 10**j
        step = 15 * (unit//10)
        a, b = fib_pair(step, modulus)
        assert a % unit == 0 and b % unit == 1
        jumps = []
        for digit in range(10):
            x, y = fib_pair(step*digit, modulus)
            assert x % unit == 0 and y % unit == 1
            jumps.append((x, y, (x//unit) % 10, ((y-1)//unit) % 10))
        stages.append((unit, step, jumps))
    assert fib_pair(15*10**(w-1), modulus) == (0, 1)
    leaves = visits = 0

    def lift(n, a, b, j, top):
        nonlocal leaves, visits
        visits += 1
        if j == w:
            assert n == 0, (k, w, n)
            leaves += 1
            return
        unit, step, jumps = stages[j-3]
        # At stage j we already know the j places on the right. Find
        # the new leading digit using only the two jump coefficients.
        digit = a // unit % 10
        am, bm = a % 10, (b-a) % 10
        for t, (x, y, u, v) in enumerate(jumps):
            r = n + step*t
            if r >= bound:
                break
            next_digit = (digit + am*v + bm*u) % 10
            if top <= next_digit < k:
                if t:
                    aa, bb = (a*y+(b-a)*x) % modulus, (b*y+a*x) % modulus
                else:
                    aa, bb = a, b
                assert aa//unit % 10 == next_digit
                lift(r, aa, bb, j+1, next_digit)

    a, b = 0, 1
    for n in range(1500):
        c = a % 1000
        if c % 10 <= c//10 % 10 <= c//100 < k:
            lift(n, a, b, 3, c//100)
        a, b = b, (a+b) % modulus
    assert (a % 1000, b % 1000) == (0, 1)
    assert leaves == 1
    return visits, leaves


def run(path):
    assert sha256(path.read_bytes()).hexdigest() == ARCHIVE
    with zipfile.ZipFile(path) as z:
        src = z.read('fibonacci-987/Fibonacci987/Prefix.lean').decode()
    pattern = r'def r([2-5]) : Round := ⟨⟨10\^(\d+),(\d+),(\d+),(\d+)⟩'
    rows = [tuple(map(int, row)) for row in re.findall(pattern, src)]
    assert [(k, e) for k, e, *_ in rows] == [(2, 170), (3, 105), (4, 71), (5, 37)]
    for (k, e, p, q, inv), w in zip(rows, (182, 117, 83, 49)):
        print('Round', k, 'leading words and possible z', leading(e, k, w, p, q, inv), flush=True)
        print('Round', k, 'trailing nodes and indices below 500', trailing(e, k, w), flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        sys.exit('usage: python3 sieves.py source.zip (without -O)')
    run(Path(sys.argv[1]))

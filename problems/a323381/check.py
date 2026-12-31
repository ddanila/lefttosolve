#!/usr/bin/env python3
"""Check all small odd inputs independently, the exact constants and the source records."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys


def logs(x):
    """Enclose log(x) for x >= 1 using exact, rapidly convergent series."""
    e = 0
    while x > 2:
        x /= 2
        e += 1
    u = (x-1)/(x+1)
    assert 0 <= u <= Q(1, 3)
    a = sum(2*u**j/j for j in range(1, 45, 2))
    b = a + 2*u**45/(45*(1-u*u))
    if e:
        l, h = logs(Q(2))
        return a+e*l, b+e*h
    return a, b


def check_bounds():
    # Compare n^(1/4 - 0.1239756) and 13.848476/2.573276 using exact intervals.
    delta = Q(1, 4)-Q("0.1239756")
    lo, hi = logs(Q("13.848476")/Q("2.573276"))
    assert logs(Q(630658))[1]*delta < lo < hi < logs(Q(630659))[0]*delta
    assert (Q(14)/Q('2.57'))**8 < Q(11, 2)**8 < 1048576
    assert Q('2.57') < Q('2.573276') and 14 > Q('13.848476') and delta > Q(1, 8)
    print("Crossover strictly between 630658 and 630659. Relaxed constants pass.")


def quad(x, y, z):
    return x*x + 2*y*y + 5*z*z + x*z


def bfile_check(path):
    # Both signs of z and 2x+z are needed for representation counts.
    ref = dict(tuple(map(int, line.split())) for line in path.read_text().splitlines()
               if line.strip() and not line.startswith('#'))
    assert list(ref) == list(range(10001))
    counts = Counter()
    for z in range(-45, 46):
        for x in range(-124, 125):
            a = quad(x, 0, z)
            if a > 10000:
                continue
            r = isqrt((10000-a)//2)
            for y in range(-r, r+1):
                counts[quad(x, y, z)] += 1
    assert set(counts) <= set(ref)
    assert all(counts[i] == n for i, n in ref.items())
    print(len(ref), "OEIS counts matched,", counts.total(), "signed triples")


def direct():
    # Search the original form for witnesses, without triangular numbers or bitsets.
    N = 2**20
    S = {}
    for z in range(isqrt(4*N//19)+1):
        for x in range(-1200, 1201):
            t = quad(x, 0, z)
            if 0 < t <= N and t % 2:
                S.setdefault(t, (x, z))
    hist = Counter()
    for n in range(1, N+1, 2):
        for y in range(72):
            t = n-2*y*y
            if t in S:
                x, z = S[t]
                assert quad(x, y, z) == n
                hist[y] += 1
                break
        else:
            raise AssertionError(n)
    assert hist.total() == 524288
    print(len(S), "odd binary values,", hist.total(), "witnesses, largest y", max(hist))


def traces():
    # E: y²+xy+y = x³+x²+1. The smooth model includes the point at infinity.
    b2, b4, b6, b8 = 5, 1, 5, 6
    assert b2*b2-24*b4 == 1
    assert -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6 == -2**5*19
    ap = {}
    checks = 0
    for p in range(2, 132):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        def count(d):
            return 1+sum((Y*Y-d*(4*x**3+5*x*x+2*x+5)) % p == 0
                         for x in range(p) for Y in range(p))
        a = p - sum((y*y+x*y+y-x**3-x*x-1) % p == 0
                    for x in range(p) for y in range(p))
        ap[p] = a
        if p in (2, 19):
            assert abs(a) == 1
            continue
        assert p+1-count(1) == a
        for d in (-152, -152*3, -152*5, -152*7, -152*11, -152*13, -152*17):
            if d % p:
                s = 1 if pow(d, (p-1)//2, p) == 1 else -1
                assert p+1-count(d) == s*a
                checks += 1
    assert [1, ap[2], ap[3], ap[2]**2, ap[5], ap[2]*ap[3]] == [1, 1, -1, 1, -4, -1]
    print(len(ap), "primes, first six Fourier coefficients and", checks, "twisted traces")


def records(directory):
    expected = {
        'work.pdf': 'b762306523801e75adf8b2ff369fa5b9536bce2d6d9ae0bdb2d09ef0e96c2b8c',
        'final.pdf': 'a2406c309127bd2d81261c4a0749347b620cf9bbbeedb9d715f225cf37eaadc9',
        'bfile': '28428729fb511bafb73cc83b9e823a2879f63462747f965c7000fbf58f772a26',
        'mit/elliptic': 'ec01abdf23ccae75304f28d71467ee269bfef99b396d99825f6ab64b129b1031',
        'mit/ECron': 'f76528b0f5931216e71764e6309b6722a6d720bf403a0b8a7e26843b52eaa0e9',
        'mit/ECnano': 'ae2396fbe372b7a0292cde2afc5894b211053ef0807a428fc5c5d829ce590cd6',
        'mit/ECcmp': 'f046d668105251c23d3382b68c0dbbeba694ef4cea59fc91967b536be899d9ae',
        'mit/Dron': 'e339172d9986d1518f6d76531fda28e94adc92a5e412b31603b16aadbc92bf5d',
        'mit/Dnano': '6cd52b9f75a2f910a7cfa14267e77cae947eef0bb6c70b1ce3a9d6a44cec2ad1',
        'mit/Dcmp': '564813be5bf42f1f9c48aeeed52f4e0a430a0e7ae29bb77a1bd09c899493f4b2',
    }
    for f, want in expected.items():
        assert sha256((directory/f).read_bytes()).hexdigest() == want, f
    for tag, name, num, count in (('EC', 'EllipticRH', 457751, 1),
                                  ('D', 'ExtendedRiemannHypothesis', 133152, 3)):
        for end, method in [('ron', 'con-ron'), ('cmp', 'con-leche-compare'), ('nano', 'nanoda')]:
            data = (directory/'mit'/(tag+end)).read_text()
            assert data.strip().endswith(f'{name}-{method} exit=0')
            if end == 'ron':
                assert f'accepted {num} declarations (--verified)' in data
            if end == 'cmp':
                assert f'{count} axioms justified by the solution' in data
                assert f'({num+4} declarations accepted) (--verified)' in data
    print(len(expected), 'source hashes and six MIT check logs matched')
    bfile_check(directory/'bfile')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv) > 1:
        records(Path(sys.argv[1]))
    check_bounds()
    direct()
    traces()

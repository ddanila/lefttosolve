"""Test nonconstant rational heads against square denominator constraints."""
import json
from math import gcd, isqrt, prod
from pathlib import Path


def periods(factors):
    seen = set()
    for width, factors_at_width in enumerate(factors, 1):
        modulus = 10**width - 1
        assert prod(p**e for p, e in factors_at_width) == modulus
        # The largest D such that D^2 divides this decimal repunit times nine.
        max_root = prod(p**(e//2) for p, e in factors_at_width)
        for c in range(2, max_root+1):
            if max_root % c or c in seen:
                continue
            seen.add(c)
            yield width, c, max_root


def repeating_length(word):
    return next(t for t in range(1, len(word)+1)
                if word[t:] + word[:t] == word)


def check(width, c, max_root):
    u = 10**width - 1
    # A reduced denominator d^2 has period ord_{d^2}(10).
    possible = {next(t for t in range(1, width + 1) if pow(10, t, d*d) == 1)
                for d in range(2, max_root+1) if max_root % d == 0}
    residues = {r for r in range(1, c*c) if gcd(r, c) == 1}
    cycles = constant = wrong_period = wrong_denominator = 0
    while residues:
        r = min(residues)
        start = r
        word = []
        for _ in range(width):
            residues.remove(r)
            digit, r = divmod(10*r, c*c)
            word.append(digit)
        assert r == start
        diffs = [abs(x-y) for x, y in zip(word, word[1:] + word[:1])]
        cycles += 1
        if not any(diffs):
            constant += 1
            continue
        b = int(''.join(map(str, diffs)))
        den = u // gcd(u, b)
        period = repeating_length(diffs)
        if den != 1:
            assert period == next(t for t in range(1, width + 1) if pow(10, t, den) == 1)
        if period not in possible and den != 1:
            wrong_period += 1
        elif isqrt(den)**2 != den:
            wrong_denominator += 1
        else:
            raise ValueError((width,c,r,den,diffs))
    return cycles, constant, wrong_period, wrong_denominator


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('factors.json').read_text())
    for w, c, d in periods(data):
        print(w, c, *check(w, c, d))

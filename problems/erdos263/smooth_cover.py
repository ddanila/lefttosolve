"""Exact covers for Q(x)=4x²-1+s*2^i*q^j over primes away from 2q."""
from math import isqrt


def primes(limit):
    return [p for p in range(3, limit+1, 2)
            if all(p % d for d in range(2, isqrt(p)+1))]


def exclusions(p, depth=12):
    """Map each excluded nonzero constant to a root and backward depth."""
    square = {i*i % p: i for i in range(p//2+1)}
    half = (p+1)//2
    result = {}
    for r in range(p):
        c = (1-4*r*r) % p
        if not c or c in result:
            continue
        def value(t):
            return (4*t*t-1+c) % p
        targets = {(-value(r+1)) % p}
        for j in range(1, depth+1):
            x, y = value(r-j), value(r-j+1)
            if not x:
                break
            prev = set()
            for v in targets:
                root = square.get((y*y+4*x*v) % p)
                if root is not None:
                    prev.update((((root-y)*half) % p, ((-root-y)*half) % p))
            targets = prev
            if not targets:
                result[c] = r, j
                break
    return result


def sieve(q, tables, periods=(24, 120, 720, 5040, 10080, 30240)):
    """Lift only surviving classes. Both exponents can be negative."""
    left = [(s, 0, 0) for s in (1, -1)]
    old = 1
    used = set()
    for m in periods:
        if m % old:
            raise ValueError('incompatible periods')
        ps = [p for p in tables if p not in used and pow(2,m,p) == pow(q,m,p) == 1]
        used.update(ps)
        powers = [(p, tables[p], {i:pow(2,i,p) for a in {t[1] for t in left} for i in range(a,m,old)},
                   {j:pow(q,j,p) for b in {t[2] for t in left} for j in range(b,m,old)}) for p in ps]
        left = [(s,i,j) for s,a,b in left for i in range(a,m,old) for j in range(b,m,old)
                if all(s*u[i]*v[j] % p not in bad for p,bad,u,v in powers)]
        yield m, len(used), left
        old = m
        if not left:
            break


if __name__ == '__main__':
    tables = {p: exclusions(p) for p in primes(1000)}
    for q in (3, 5, 7):
        for m, n, left in sieve(q, tables):
            print(q, m, n, len(left), left[:2], flush=True)
        for s,i,j in left[:2]:
            print('representative', s,i,j, next((p for p in tables if p != q and
                  s*pow(2,i,p)*pow(q,j,p) % p in tables[p]), None))

"""Exact finite-field controls for +3 runs. All modulus arguments are primes >= 5."""
from math import isqrt, prod


def primes(limit):
    return [p for p in range(5, limit+1, 2)
            if all(p % d for d in range(3, isqrt(p)+1, 2))]


def suffix(p):
    """Count forced final b=1 steps at phases 1,...,p-1, requiring w(0)=-1."""
    states = set(range(1, p))
    last = 0
    for i in range(1, p):
        # The two preimages of -1 are -1 and -i. They coincide at 1.
        if i > 1 and p-i in states:
            last = i
        inv = pow(i, -1, p)
        states = {w*(i+1+w)*inv % p for w in states}
        states.discard(0)
    return p-1-last


def protected(p, length):
    """Sufficient condition for length steps by the local discriminants."""
    return p > length+1 and all(pow(-k*(3*k+4), (p-1)//2, p) == p-1
                                for k in range(1, length+1))


if __name__ == '__main__':
    data = {p: suffix(p) for p in primes(10000)}
    print('primes', len(data), 'empty suffix', [p for p in data if not data[p]])
    print('entire cycle of nonzero phases', [p for p in data if data[p] == p-1])
    selected = [p for p in data if p <= 1000 and data[p] >= 100]
    print('100 steps', len(selected), 'primes, product digits', len(str(prod(selected))))
    for length in (1, 2, 3, 4, 5, 6, 8, 10, 12):
        print(length, next(p for p in primes(40000) if protected(p, length)))

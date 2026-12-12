"""Exact search for two-prime A394555 certificates by lifting polynomial roots."""
from math import gcd, isqrt


def ilog(p, x):
    """Floor logarithm of a positive integer."""
    if p == 2:
        return x.bit_length()-1
    low, high = 0, x.bit_length()
    while high-low > 1:
        mid = (low+high)//2
        if p**mid <= x:
            low = mid
        else:
            high = mid
    return low


def total(p, q, a, b):
    """Sum p^i q^j up to p^(a-1) q^(b-1), with a,b the full exponents."""
    x = p**(a-1)*q**(b-1)
    result, power = 0, 1
    while power <= x:
        row = (p**(1+ilog(p, x//power))-1)//(p-1)
        result += power*row
        power *= q
    return result


def witness(p, q, a, b):
    s = total(p, q, a, b)
    for r in (p, q):
        while s % r == 0:
            s //= r
    return s == 1


def primes(p, limit):
    sieve = bytearray([1])*(limit+1)
    for d in range(2, isqrt(limit)+1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit-d*d)//d+1)
    return (q for q in range(p+1, limit+1) if sieve[q])


def candidates(p, a, b, digits):
    """A superset of all possible q in (p,p^digits), possibly including composites."""
    cutoff = b*p**a//(p-1)
    yield from primes(p, min(cutoff, p**digits-1))
    # For larger q, either v < b-1 (zero correction) or v = b-1.
    # In the latter case the correction is (p-1)*p^u.
    corrections = [0]+[(p-1)*p**u for u in range(a, ilog(p, cutoff)+1)]
    for correction in corrections:
        leading = p**a-1-correction
        roots, modulus = [0], 1
        for length in range(1, digits+a):
            previous, modulus = modulus, modulus*p
            lifted = []
            for root in roots:
                for q in range(root, modulus, previous):
                    if q % p == 0:
                        continue
                    value = leading
                    for _ in range(b-1):
                        value = (value*q-1) % modulus
                    if value == 0:
                        lifted.append(q)
                        # length = a + floor(log_p(q)).
                        if q > cutoff and modulus <= q*p**a < modulus*p:
                            yield q
            roots = lifted
            if not roots:
                break


def search(p, a, b, digits):
    count = 0
    for q in candidates(p, a, b, digits):
        count += 1
        if witness(p, q, a, b):
            raise ValueError((p, q, a, b))
    return count


def odd_family(a, b):
    """For p=2 and odd b there are no unit roots even modulo two."""
    if a < 2 or b < 3 or b % 2 == 0:
        raise ValueError((a, b))
    count = 0
    for q in primes(2, b*2**a):
        count += 1
        if witness(2, q, a, b):
            raise ValueError((2, q, a, b))
    return count


if __name__ == '__main__':
    for p in (2, 3, 5, 7):
        for a, b in ((6, 4), (4, 6)):
            digits = 512
            print(p, a, b, digits, search(p, a, b, digits), flush=True)
    for a in (6, 9, 10):
        exponents = [b for b in range(3, 100, 2)
                     if 1 < gcd(a, b) < min(a, b)]
        checked = sum(odd_family(a, b) for b in exponents)
        print(2, a, exponents, "all primes", checked, flush=True)

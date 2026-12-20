"""Scan the two-quartic criterion using the sum of two squares theorem."""
from math import isqrt


def scan(limit):
    bound = 2*limit
    prime = bytearray([1])*(bound+1)
    for p in range(2, isqrt(bound)+1):
        if prime[p]:
            for i in range(p*p, bound+1, p):
                prime[i] = 0
    bad = [i for i in range(3, bound+1, 4) if prime[i]]

    def two_squares(x):
        # Exclude squares so that both coordinates must be nonzero.
        if x == isqrt(x)**2:
            return False
        for p in bad:
            if p*p > x:
                break
            while x % p == 0:
                x //= p
                if x % p:
                    return False
                x //= p
        # After removing bad prime squares, at most one bad prime can remain.
        while x % 2 == 0:
            x //= 2
        return x % 4 == 1

    def covers(n):
        total = 5*n*n
        for k in range(5, isqrt(isqrt(total//9))+1, 5):
            q = 9*k**4
            # 4*(total-q-h^4) <= min(q,h^4)
            low = max(4*(total-q)//5, total-q-q//4)
            for h in range(isqrt(isqrt(total-q)), isqrt(isqrt(low))-1, -1):
                d = total-q-h**4
                if h % 5 and d % 4 == 0 and 4*d <= min(q,h**4) and two_squares(d//4):
                    return True
        return False

    misses = [n for n in range(1, limit+1) if n % 4 and not covers(n)]
    print('Through', limit, 'misses outside multiples of four:', len(misses))
    print('Last misses:', misses[-12:])


if __name__ == '__main__':
    scan(100_000)

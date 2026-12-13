"""Compare complete-block valuations with and without opposite prime residues."""

from math import isqrt


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for i in range(2, isqrt(limit) + 1):
        if prime[i]:
            prime[i*i::i] = bytes((limit - i*i)//i + 1)
    return prime


def compare(p):
    k = (p - 1) // 2
    M = p*k
    prime = sieve(M)
    assert p >= 5 and prime[p] and 2*M < p*p
    for half in (False, True):
        deleted = [0]*p
        kept = [0]*p
        pairs = 0
        for x in range(1, M + 1):
            r = x % p
            if prime[x] and (not half or r <= k):
                deleted[r] += 1
            else:
                pairs += kept[-r]
                kept[r] += 1
        D = sum(deleted)
        n = M - D
        m = (D+p-1)//p
        G = sum(deleted[i]*deleted[-i] for i in range(1, k+1))
        required = sum(j//p for j in range(n))
        assert deleted[0] == 1
        assert 2*(pairs-required) == 2*G - 2*m*D + p*m*(m-1) + (p-1)*k + 2
        print(p, "half" if half else "all", D, G, pairs, required, pairs-required)


if __name__ == "__main__":
    print("p mode deleted opposite_pairs valuation required surplus")
    for p in (101, 193, 257, 401, 1009, 2017):
        compare(p)

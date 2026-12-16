"""Measure the large-pair condition without constructing factorials."""
from collections import Counter


def sample(limit):
    spf = list(range(limit+1))
    for p in range(2, limit+1):
        if spf[p] == p:
            for n in range(p*p, limit+1, p):
                if spf[n] == n:
                    spf[n] = p
    exponents = Counter()
    histogram = Counter()
    first = {}
    last_miss = {}
    for k in range(2, limit+1):
        x = k
        while x > 1:
            p = spf[x]
            x //= p
            e = exponents[p]
            if e:
                histogram[e] -= 1
                if not histogram[e]:
                    del histogram[e]
            exponents[p] += 1
            histogram[e+1] += 1
        left = Counter(histogram.values())
        j = 0
        while len(left) > 1:
            right = Counter(left.values())
            if max(left.values()) * max(right.values()) > sum(left.values()):
                if j not in first:
                    # Independent Legendre calculation on each new witness.
                    profile = []
                    for prime in range(2, k+1):
                        if spf[prime] == prime:
                            power, count = prime, 0
                            while power <= k:
                                count += k // power
                                power *= prime
                            profile.append(count)
                    for _ in range(j+1):
                        profile = list(Counter(profile).values())
                    assert Counter(profile) == left
                    for _ in range(3):
                        profile = list(Counter(profile).values())
                    assert len(profile) > 1
                    first[j] = k
            if left[1] * right[1] <= sum(left.values()):
                last_miss[j] = k
            left = right
            j += 1
    return first, last_miss


if __name__ == '__main__':
    print(sample(100000))

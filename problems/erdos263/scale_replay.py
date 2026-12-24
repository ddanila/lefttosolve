"""One fixed seed across several observation lengths and lag scales."""
from fractions import Fraction
from itertools import product
from math import lcm

from cubic_prime import replay
from origin_signal import seeds, continuation
from plateau import alternating, differences


def third(word):
    return differences(differences(differences(word)))


def multi(word, i, lag):
    h = third(word)
    assert i+3*lag < len(word)
    result = word[i+3*lag]-3*word[i+2*lag]+3*word[i+lag]-word[i]
    assert result == sum(h[i+j+k+r] for j, k, r in product(range(lag), repeat=3))
    return result


def long_origin(length=2048, bits=6):
    n, seed, word = alternating(length, bits)
    rows = []
    for m in (256, 512, 1024, 2048, 4096, 8192):
        if m > length:
            continue
        w = word[:m+2]
        for p in (8, 9, 25):
            assert replay(w, seed, p) == m-1
        h = third(w)
        assert all(x == -y and x for x, y in zip(h, h[1:]))
        assert all(multi(w, 0, l) == (l % 2)*h[0] for l in (1, 2, 3, 8, 15, 16))
        rows.append((m, len(h), sum(x < 0 for x in h)))
    # Replay the unseen continuation from a short prefix. The construction
    # already verifies every step of the full word using exact intervals.
    prefix, why = continuation(n, seed, word[:10], extra=24)
    assert why == 'limit' and prefix == word[:34]
    return n, rows


def origins():
    count = comparisons = 0
    for _, word, inputs in seeds():
        count += 1
        q = inputs[0]*word[0]-word[1]
        z, weights = [], []
        p = ell = 1
        for b in inputs:
            z.append(Fraction(p, b))
            weights.append(p//ell)
            p *= b
            ell = lcm(ell, b)
        signals, h = third(z), third(word)
        err = [q*x-y for x, y in zip(signals, h)]
        assert all(0 < x < Fraction(1, 2) for x in err)
        assert all(x > y for x, y in zip(err, err[1:]))
        lattice = [Fraction(x,c) for x,c in zip(h[:len(signals)],weights)]
        assert all(x.denominator == 1 for x in lattice)
        values = [x/c for x,c in zip(signals,weights)]
        def loss(xs):
            return sum(max(0,x-y) for x,y in zip(xs,xs[1:]))
        for end in range(1,len(signals)+1):
            excess = q*loss(values[:end])-loss(lattice[:end])
            assert 0 <= excess <= err[0]/weights[0]-err[end-1]/weights[end-1]
        for i, x in enumerate(signals):
            for j in range(i+1, len(signals)):
                comparisons += 1
                assert (h[i]-h[j]) % weights[i] == 0
                assert (x < signals[j]) == (h[i] < h[j])
                if h[i] > h[j]:
                    assert q*(x-signals[j]) > weights[i]
        for l in range(1, (len(word)-1)//3+1):
            multi(word, 0, l)
    return count, comparisons


if __name__ == '__main__':
    print(origins(), flush=True)
    print(long_origin(), flush=True)

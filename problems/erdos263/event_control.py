"""Exact controls for local potentials on determinant events."""
from fractions import Fraction
from math import gcd, lcm, prod
from collections import Counter
from retained import hybrid
from singleton import determinant, replay


def specialize(offsets, t):
    """At N=-c_j, start with b_0=t and evaluate the earlier transitions."""
    word = [Fraction(x-offsets[-1]) for x in offsets]
    z = t*word[0]-word[1]
    for x, y in zip(word, word[1:]):
        z *= (z+y)/x
    return -z


def pattern(edges):
    c = [Fraction(0), Fraction(1)]
    residues = [None]
    for j in range(1, edges+1):
        for t in range(1, 100000):
            jump = specialize(c, t)
            if jump <= 0 or jump == c[-1]-c[-2]:
                continue
            trial = c+[c[-1]+jump]
            if trial[-3]*trial[-1] == trial[-2]**2:
                continue
            if j >= 3 and not determinant(trial[-5:]):
                continue
            c = trial
            residues.append(t)
            break
        else:
            raise ValueError('control search exhausted')
    scale = lcm(*(x.denominator for x in c))
    return [int(x*scale) for x in c], residues


def construct(edges, bits=10):
    """Produce a clean band window with every available determinant nonzero."""
    c, residues = pattern(edges)
    # Scale offsets so each prime in any difference divides every offset.
    period = lcm(c[1], *(y-x for j,y in enumerate(c) for x in c[:j]))
    N = 1+period*c[-1]*(1 << (bits+edges+6))
    Y = [N+period*x for x in c]
    while any(determinant(Y[i:i+5]) == 0 for i in range(edges-2)):
        Y = [x+period for x in Y]
    modulus = prod(Y[1:-1])
    first = sum(t*(modulus//x)*pow(modulus//x,-1,x)
                for x,t in zip(Y[1:-1], residues[1:])) % modulus
    n = (modulus.bit_length()+bits+edges+8).bit_length()
    A = 1 << (1 << n)
    b = A+(first-A) % modulus
    inputs = []
    for i, (x,y) in enumerate(zip(Y,Y[1:])):
        assert 0 < 8*(y-x) <= x and abs(b-A)*(1 << bits) < A
        assert gcd(x,y) == 1 and 2*y < b
        inputs.append(b)
        if i < edges:
            c, rem = divmod(b*b*x+Y[i+2], y)
            assert rem == 0
            b = c-b
            A *= A
    return n, Y, inputs


def profile(n, split, depth):
    """Each maximal continuation counted with its initial scaling weight."""
    stats = Counter()
    def observe(start, word, weight, reason):
        previous = None
        for i in range(len(word)-4):
            x,y,z,w,t = word[i:i+5]
            D = determinant((x,y,z,w,t))
            if not D:
                continue
            a, b, c = gcd(x,y), gcd(y,z), gcd(z,w)
            stats['events'] += weight
            stats['equal gcd' if a == c else 'growth'] += weight
            stats['max normalized'] = max(stats['max normalized'], abs(D)//(a*b*c))
            if previous is not None:
                stats['gap',i-previous] += weight
            previous = i
    hybrid(n,split,depth,observe=observe)
    return dict(stats)


def targeted(n, depth=10):
    """Primitive near-diagonal heights, inputs within 32 units of the target."""
    A = 1 << (1 << n)
    hits = Counter()
    for x in range(1 << (n-1), (1 << n)+1):
        for y in range(x-3, min(x+3,1 << n)+1):
            if x == y or gcd(x,y) != 1 or 8*abs(y-x) > x:
                continue
            for b in range(A-32,A+33):
                Y,_,reason = replay(n,b,x,y,depth)
                hits['seeds'] += 1
                hits[reason] += 1
                hits['deepest'] = max(hits['deepest'],len(Y)-2)
                if len(Y) >= 5:
                    hits['at least three'] += 1
                    hits['nonzero first'] += bool(determinant(Y[:5]))
    return dict(hits)


if __name__ == '__main__':
    for n in (6,7,8):
        print('targeted',n,targeted(n),flush=True)
    for e in range(3, 6):
        n, Y, inputs = construct(e)
        print('control',e,n,Y[0].bit_length(),len(inputs),flush=True)
    for args in [(4,3,8),(5,5,17)]:
        print(args,profile(*args),flush=True)

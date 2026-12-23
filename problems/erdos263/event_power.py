"""Exact controls for local determinant changes and the power alternative."""
from collections import Counter
from itertools import product
from math import gcd

from event_control import construct
from singleton import determinant, replay


def data(word):
    h = [x*z-y*y for x,y,z in zip(word,word[1:],word[2:])]
    d = [determinant(word[i:i+5]) for i in range(len(word)-4)]
    for i,v in enumerate(d):
        assert h[i]*h[i+2]-h[i+1]**2 == word[i+2]*v
    return h,d


def inspect(word, counts):
    h,d = data(word)
    assert len(d) == 3
    counts['windows'] += 1
    gap = d[0]*d[2]-d[1]**2
    if not gap:
        return
    assert h[2] and gap % h[2] == 0
    counts['defects'] += 1
    if abs(h[2]) < min(abs(h[1]),abs(h[3])):
        counts['isolated'] += 1
    if any(1048576*v*v > x for v,x in zip(d,word)):
        counts['determinant'] += 1
        return
    if any(128*abs(y-x)**3 > x*x for x,y in zip(word,word[1:])):
        counts['jump'] += 1
        return
    counts['steep'] += 1
    assert any(1024*abs(h[j]) >= 2048*abs(h[k])+word[j]
               for j in range(5) for k in (j-1,j+1) if 0 <= k < 5)


def isolated():
    """Arbitrary integer windows with H_2 = 1, no input requirements."""
    counts = Counter()
    for n in (16,64,256,1024,4096):
        x = n*n+1
        for a,b,c,d in product(range(-3,4),repeat=4):
            inspect([x-2*n+a,x-n+b,x,x+n,x+2*n+1,x+3*n+c,x+4*n+d],counts)
    return counts


def seeds():
    """Actual exact edges and input bands, with no restriction on H_2."""
    counts = Counter()
    for b in range(2**32-256,2**32+257):
        for x in range(16,257):
            for y in range(x-x//8,x+x//8+1):
                if gcd(x,y) != 1:
                    continue
                path,_,reason = replay(5,b,x,y,5)
                if reason == "limit":
                    inspect(path,counts)
    return counts


def clean(bits):
    n,w,inputs = construct(5,bits)
    h,d = data(w)
    assert all(h) and all(d)
    for i,b in enumerate(inputs[:-1]):
        assert b*b*w[i]+w[i+2] == (b+inputs[i+1])*w[i+1]
        assert gcd((b*w[i]-w[i+1])*b,w[i+1]) == 1
    return n,w,d


if __name__ == '__main__':
    print('arbitrary',isolated())
    print('exact',seeds())
    for bits in (12,24,48,96):
        n,w,d = clean(bits)
        print(bits,n,[v.bit_length() for v in d],
              [1048576*v*v > x for x,v in zip(w,d)],d[0]*d[2] != d[1]**2)

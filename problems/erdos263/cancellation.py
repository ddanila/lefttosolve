"""Finite equal-size collisions, adaptive drops and fixed-origin transport."""
from fractions import Fraction
from itertools import accumulate
from math import prod
from origin_signal import seeds


def pivots(word,d):
    # Process from the right. Every old sum has a representative not
    # using i, so collisions with the shifted dictionary pivot at i.
    assert 0 < d <= len(word)
    sums = {(0,)*(d+1): ()}
    hit = {}
    for i in reversed(range(len(word)-d+1)):
        col = (1,*word[i:i+d])
        new = {}
        for key,indices in sums.items():
            k = tuple(x+y for x,y in zip(key,col))
            if k in sums:
                a,b = (i,*indices),sums[k]
                hit[i] = (sorted(set(a)-set(b)),sorted(set(b)-set(a)))
            else:
                new[k] = (i,*indices)
        sums.update(new)
    n = len(word)-d+1
    assert 2**(n-len(hit)) <= len(sums) <= (n+1)*(n*max(word)+1)**d
    return hit


def replay():
    origins = checks = 0
    for _,word,b in seeds():
        origins += 1
        q = b[0]*word[0]-word[1]
        z = [Fraction(prod(b[:i]),v) for i,v in enumerate(b)]
        for d in (1,2,3):
            for i,(left,right) in pivots(word[:-1],d).items():
                assert left[0]==i<right[0] and len(left)==len(right)
                for k in range(d):
                    j = i+k
                    def delta(f):
                        return sum(f(x+k) for x in left)-sum(f(x+k) for x in right)
                    assert not delta(word.__getitem__)
                    stride = delta(lambda t: prod(b[j:t]))
                    assert stride % b[j] == 1 % b[j]
                    assert not (word[j]*stride) % (q*prod(b[:j]))
                    r = Fraction(word[j+1],b[j])
                    gap = -delta(z.__getitem__)
                    assert 6*r <= 7*q*gap <= 8*r
                    assert 6*z[j+1] <= 7*b[j]*gap <= 16*z[j+1]
                    checks += 1
    return origins,checks


def adaptive(n):
    # A pulse for which the coefficient must change between two edges.
    increments = [Fraction(2),-1,Fraction(1,7)]+[Fraction(-8,7*n)]*n
    return list(accumulate(increments,initial=Fraction(1)))


def drops(u,weights):
    return [max(0,min((x-y)+a*(y-z) for a in weights))
            for x,y,z in zip(u,u[1:],u[2:])]


if __name__ == '__main__':
    print(replay())

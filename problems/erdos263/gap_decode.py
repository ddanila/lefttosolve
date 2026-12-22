"""Exact signed continued-fraction test for consecutive Erdős 263(i) inputs."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from normal import census
from triples import decode as old_decode, predict as old_predict


@dataclass(frozen=True)
class Code:
    c: int
    m: int

    def tail(self, b):
        u = self.m-self.c
        return u, b*u-self.m

    def residual(self, b, following):
        return b*b*self.c-(b*b-b+1-following)*self.m

    def predict(self, b, following):
        r = self.residual(b, following)
        g = gcd(b*b, self.m)
        assert gcd(r, self.m) == g
        return Code(r//g, (self.m+r)//g)

    def links(self, b, following, other):
        return self.residual(b, following)*(other.m-other.c) == self.m*other.c


def convergents(a, d, cap):
    """Signed regular continued fractions, with an exclusive denominator cap."""
    p, r, q, s = 0, 1, 1, 0
    while d:
        k, rem = divmod(a, d)
        p, r, q, s = r, k*r+p, s, k*s+q
        if s >= cap:
            break
        yield Code(r, s)
        a, d = d, rem


def decode(i, b, following):
    """Return the unique GapDecode263.Hit, or None when the local test fails."""
    if i < 0 or min(b, following) <= 0:
        raise ValueError('nonnegative index and positive inputs required')
    cap = 1 << i
    if b <= 2*cap:
        return None
    gap = b*b-b+1-following
    for s in convergents(gap, b*b, cap):
        if 0 < 2*abs(s.c) < s.m and 2*abs(s.residual(b, following)) < s.m:
            return s
    return None


def accepts(i, b, following, last):
    s, t = decode(i, b, following), decode(i+1, following, last)
    return s is not None and t is not None and s.links(b, following, t)


def continuation(b, s):
    """The unique possible following input for a centered code, or None at a tie."""
    q, r = divmod(b*b*s.c, s.m)
    if 2*r == s.m:
        return None
    return b*b-b+1-q-int(2*r > s.m)


def scan(rows, offset, stats, prefix):
    decoded = []
    for j, ((b, u, v), (following, _, _)) in enumerate(zip(rows, rows[1:])):
        old = old_decode(b, following)
        stats[prefix+'old_hits'] += int(old is not None)
        if j:
            prev = rows[j-1][0]
            stats[prefix+'old_links'] += int(old_predict(prev, b) == following)
        i = offset+j
        s = decode(i, b, following)
        decoded.append(s)
        stats[prefix+'pairs'] += 1
        if s is None:
            continue
        assert old == (s.m-s.c, s.m, s.m+s.residual(b, following))
        stats[prefix+'hits'] += 1
        stats[prefix+'negative'] += int(s.c < 0)
        stats[prefix+'true'] += int(s.tail(b) == (u, v))
        stats[prefix+'cancellation'] += int(gcd(b*b, s.m) > 1)
        assert continuation(b, s) == following
        assert gcd(*s.tail(b)) == 1
        if j == 0 or decoded[j-1] is None:
            continue
        stats[prefix+'both'] += 1
        prev, _, _ = rows[j-1]
        z = decoded[j-1]
        link = z.links(prev, b, s)
        assert link == (z.predict(prev, b) == s)
        assert link == (Fraction(*z.tail(prev)) == Fraction(1, prev)+Fraction(*s.tail(b)))
        if link:
            assert old_predict(prev, b) == following
            stats[prefix+'linked'] += 1
            stats[prefix+'true_link'] += int(s.tail(b) == (u, v))
            assert 2*gcd(prev*prev, prev*prev-prev+1-b) < z.m


def replay(limit=256):
    stats = Counter()

    def observe(states, steps, q, start, v, alternative, offset):
        if not alternative and start:
            return
        rows = []
        for u, x, g in steps[start:]:
            b, rem = divmod(v+g*x, u)
            assert not rem
            rows.append((b, u, v))
            v = b*v//g
        label = 'alt_' if alternative else ''
        stats[label+'windows'] += 1
        stats[label+'triples'] += max(0, len(rows)-2)
        scan(rows, offset+start, stats, label)

    census(limit, observe=observe, indexed=True)
    return stats


if __name__ == '__main__':
    print(dict(replay()))

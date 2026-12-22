"""Shared cancellation minima on reduced reciprocal-tail windows."""
from collections import Counter
from heapq import heappop, heappush
from math import factorial, gcd, isqrt, lcm, prod

from prime_history import replay
from skip_cost import families, first_failure, primes

PRIMES = (2, 3, 5, 7, 11, 13)
JOINT = prod(PRIMES)
LIFT = lcm(JOINT, 8, 9, 25)


def _progression(equations, M):
    """Least positive solution and step for simultaneous linear congruences."""
    r, period = 0, 1
    for a, t in equations:
        d = gcd(a*period, M)
        q, rem = divmod(t-a*r, d)
        if rem:
            return None
        r += period*(q*pow(a*period//d, -1, M//d) % (M//d))
        period *= M//d
    return r or period, period


def pinned_step(b, u, v, x, y, M):
    """Minimum positive multiplier for a pinned transition, or None."""
    if M < 1:
        raise ValueError('positive modulus required')
    if gcd(u, v, M) != 1 or gcd(x, y, M) != 1:
        return None
    # Generalized CRT for x*f = b*u-v and y*f = b*v modulo M.
    pair = _progression(((x, b*u-v), (y, b*v)), M)
    if pair is None:
        return None
    r, period = pair
    assert period == M
    return r or M


def minimum(inputs, heights, M, pins=None, cap=None):
    """Exact minimum or None. With a cap, None means no path at that cost or below.

    Indices are local to the supplied window. pins maps state indices to
    denominator residues. A missing pin leaves that denominator free.
    """
    n = len(inputs)
    pins = {} if pins is None else pins
    if M < 1 or len(heights) != n+1 or any(not 0 <= i <= n for i in pins):
        raise ValueError('invalid modular window')
    if cap is not None and cap < 1:
        return None
    if any(gcd(heights[i], v, M) != 1 for i, v in pins.items()):
        return None
    if not n:
        return 1
    if len(pins) == n+1:
        total = 1
        for i, b in enumerate(inputs):
            f = pinned_step(b, heights[i], pins[i], heights[i+1], pins[i+1], M)
            if f is None:
                return None
            total *= f
        return total if cap is None or total <= cap else None
    # For each step f determines z. Enumerate successors lazily in
    # increasing product order, merging states at equal (index, f).
    queue, seen = [], set()

    def successors(i, base, extra):
        x, y = heights[i:i+2]
        t = inputs[i]*x
        if i in pins:
            extra.append((y, t-pins[i]))
        if i+1 in pins:
            extra.append((inputs[i]*y+pins[i+1], inputs[i]*t))
        pair = _progression(extra, M)
        if pair:
            f, stride = pair
            heappush(queue, (base*f, i, f, stride))

    successors(0, 1, [])
    while queue:
        cost, i, f, stride = heappop(queue)
        if cap is not None and cost > cap:
            return None
        if f+stride <= M:
            heappush(queue, (cost+(cost//f)*stride, i, f+stride, stride))
        if (i, f) in seen:
            continue
        seen.add((i, f))
        b = inputs[i]
        x, y = heights[i:i+2]
        z = (b*x-f*y) % M
        if gcd(x, z, M) != 1:
            continue
        if i+1 < n:
            successors(i+1, cost, [(f*heights[i+2], f*inputs[i+1]*y-b*z)])
        elif n in pins:
            return cost
        else:
            # At primes absent from M/d a unit lift can always be chosen.
            d = gcd(f, M)
            if b*z % d == 0 and gcd(b*z//d, y, M//d) == 1:
                return cost
    return None


def disjoint(size, offers):
    """Maximum product over disjoint step intervals, with a witness."""
    end = [[] for _ in range(size+1)]
    for m, n, c in offers:
        if not 0 <= m < n <= size or c < 1:
            raise ValueError('invalid offer')
        end[n].append((m, c))
    best = [(1, ())]
    for n in range(1, size+1):
        value, picks = best[-1]
        for m, c in end[n]:
            if best[m][0]*c > value:
                value, picks = best[m][0]*c, best[m][1]+((m, n, c),)
        best.append((value, picks))
    return best[-1]


def audit(inputs, rows):
    stats = Counter(windows=1)
    u = [s.u for s in rows]
    offers = []
    actual = [t.cancellation//s.cancellation for s, t in zip(rows, rows[1:])]
    for i, b in enumerate(inputs):
        def price(M):
            f = pinned_step(b, u[i], rows[i].v, u[i+1], rows[i+1].v, M)
            assert f == (actual[i]-1) % M+1
            return f
        single = max(price(p) for p in PRIMES)
        joint, lifted = price(JOINT), price(LIFT)
        stats['steps'] += 1
        stats['joint_gain'] += joint > single
        stats['lift_gain'] += lifted > joint
        stats['exact_joint'] += joint == actual[i]
        assert single <= joint <= lifted <= actual[i]
        if i+1 < len(inputs):
            w = u[i+2]
            target = actual[i]*actual[i+1]
            stats['pairs'] += 1
            if (target*w)**2 < b:
                stats['room'] += 1
                # Check the congruence directly even for huge moduli.
                assert actual[i]*(inputs[i+1]*u[i+1]-actual[i+1]*w) % b == 0
                if target <= 64:
                    for a in range(1, target+1):
                        for c in range(1, target//a+1):
                            if a*(inputs[i+1]*u[i+1]-c*w) % b == 0:
                                assert c == actual[i+1]
                    stats['unique_checked'] += 1
    for m in range(len(inputs)):
        for n in range(m+1, len(rows)):
            x, y = inputs[m:n], u[m:n+1]
            bound = rows[n].cancellation//rows[m].cancellation
            pins = {i-m: rows[i].v for i in range(m, n+1)}
            full = minimum(x, y, JOINT, pins)
            free = minimum(x, y, JOINT)
            start = minimum(x, y, JOINT, {0: pins[0]})
            assert free <= start <= full <= bound
            stats['intervals'] += 1
            stats['free_costly'] += free > 1
            stats['free_exact'] += free == bound
            stats['enter_gain'] += start > free
            stats['full_exact'] += full == bound
            offers.append((m, n, free))
    best, picks = disjoint(len(inputs), offers)
    assert best <= rows[-1].cancellation
    assert all(a[1] <= b[0] for a, b in zip(picks, picks[1:]))
    stats['packed_costly'] += best > 1
    stats['packed_exact'] += best == rows[-1].cancellation
    costs = {(m, n): c for m, n, c in offers}
    for label, spans in families(rows):
        if not spans:
            continue
        W = max(sum(m <= i < n for m, n in spans) for i in range(len(inputs)))
        amount = prod(costs[m, n] for m, n in spans)
        assert amount <= rows[-1].cancellation**W
        stats[label+'_costly'] += amount > 1
    return stats


def profiles():
    ps = primes(97)
    for a, degree in ((2, 2), (3, 2), (4, 2), (1, 3), (2, 3), (1, 4)):
        failures = Counter()
        for r in range(-10, 11):
            for c in range(-10, 11):
                p = first_failure(lambda x: a*x**degree+r*x+c, ps)
                failures[p] += 1
        yield a, degree, failures


def escape(length):
    """Symbolic b_i=A_i+delta_i. Never materialize A_i."""
    k, offset = 1, 0
    for i in range(2, 2+length):
        M = factorial(k)
        u = 1+M*(k*k+offset)
        x = u+M
        stride = M*x
        delta = 3*i + (1-3*i-pow(2, 1 << i, stride)) % stride
        yield i, M, u, x, delta
        offset += 1
        if offset == (k+1)**3-k*k:
            k, offset = k+1, 0


def residue_count(M, T):
    """Independent enumeration for the adaptive sieve on small moduli."""
    return sum(any(1+(a*r-1) % M <= 2*T for a in range(1, T+1)) for r in range(M))


if __name__ == '__main__':
    print(dict(replay(inspect=audit)))
    for a, degree, results in profiles():
        print(a, degree, results[None], max(p for p in results if p))

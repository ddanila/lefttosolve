"""Exact prime-power accounting for windows of reduced reciprocal tails."""
from collections import Counter
from dataclasses import dataclass
from math import gcd, prod

from normal import census


@dataclass(frozen=True)
class State:
    u: int
    v: int
    cancellation: int
    prefix: int


@dataclass(frozen=True)
class Window:
    common: int
    lost: int
    charge: int
    cores: tuple


def history(u, v, inputs):
    """The first tail is prescribed. Empty prefix at the start of this trace."""
    if min(u, v) < 1 or gcd(u, v) != 1:
        raise ValueError('positive reduced tail required')
    q = v
    P = G = 1
    states = [State(u, v, G, P)]
    for b in inputs:
        if b <= 0 or b*u <= v:
            raise ValueError('subtraction must leave a positive tail')
        raw = b*u-v
        g = gcd(raw, b*v)
        u, v = raw//g, b*v//g
        G *= g
        P *= b
        assert gcd(u, v) == 1 and G*v == q*P
        cost = P//gcd(P, v)
        assert G % cost == 0 and q*cost % G == 0
        states.append(State(u, v, G, P))
    return states


def window(inputs, states, m, n):
    """Retain the full excess valuations, without factoring the large inputs."""
    if not 0 <= m <= n < len(states) == len(inputs)+1:
        raise ValueError('window outside history')
    common = gcd(*(s.v for s in states[m:n+1]))
    lost = states[m].v//common
    G = states[m].cancellation
    charge = G*lost
    assert states[n].cancellation % (G*lost**2) == 0
    assert charge*common == states[0].v*states[m].prefix
    cores = []
    for i, b in enumerate(inputs[:m]):
        assert all(G % gcd(b, a) == 0 for a in inputs[:i])
        # Each p occurs with exponent max(0, ord_p(b)-ord_p(charge)).
        core = b//gcd(b, charge)
        assert common % core == 0
        assert all(gcd(core, a) == 1 for a in cores)
        if b > charge:
            assert core > 1
        cores.append(core)
    assert common % prod(cores) == 0
    return Window(common, lost, charge, tuple(cores))


def barrier(height, moduli):
    """First t >= height with t+i divisible by the i-th modulus."""
    t, period = height, 1
    for i, d in enumerate(moduli):
        if d < 2 or gcd(d, period) != 1:
            raise ValueError('need pairwise coprime moduli exceeding one')
        t += period*((-t-i)*pow(period, -1, d) % d)
        period *= d
    assert height <= t < height+period
    return t, period


def check(states, m, n, moduli):
    """Check every intermediate barrier and return total excess and period."""
    K = len(moduli)
    if K == 0:
        raise ValueError('positive jump cap required')
    t, period = barrier(states[m].u, moduli)
    excess = 0
    for j in range(m, n+1):
        s = states[j]
        assert s.v % period == 0 and gcd(s.u, s.v) == 1
        if j != m:
            excess += max(0, s.u-states[j-1].u-K)
        assert s.u < t+excess*period
    return excess, period


def audit(inputs, states):
    stats = Counter(windows=1)
    for m in range(len(inputs)):
        for n in range(m+1, len(states)):
            w = window(inputs, states, m, n)
            stats['intervals'] += 1
            stats['loss'] += int(w.lost > 1)
            stats['reentry'] += int(gcd(states[m].v, states[n].v) > w.common)
            stats['prior_cancel'] += int(states[m].cancellation > 1)
            stats['repeated'] += int(any(gcd(b, a) > 1 for i, b in enumerate(inputs[:m])
                                         for a in inputs[:i]))
            steps = [states[j+1].u-states[j].u for j in range(m, n)]
            if max(steps) <= 1:
                gain = states[n].u-states[m].u
                # A nonincreasing or unit-speed path hits every intervening height.
                assert w.charge % prod(b for b in inputs[:m] if b <= gain) == 0
                stats['unit_positive'] += int(gain > 0)
            divisors = sorted(c for c in w.cores if c > 1)
            for K in range(1, len(divisors)+1):
                excess, period = check(states, m, n, divisors[:K])
                assert states[n].u < states[m].u+period*(excess+1)
                stats['certificates'] += 1
                stats['with_excess'] += int(excess > 0)
                stats['without_excess'] += int(excess == 0)
                stats['all_positive'] += int(excess == 0 and min(steps) > 0)
                stats['from_size'] += int(sum(b > w.charge for b in inputs[:m]) >= K)
    return stats


def replay(limit=256, *, inspect=audit):
    totals = Counter()

    def observe(states, steps, q, start, v, alternative, offset):
        if start and not alternative:
            return
        initial = v
        inputs = []
        for u, x, g in steps[start:]:
            b, r = divmod(v+g*x, u)
            assert not r
            inputs.append(b)
            v = b*v//g
        rows = history(steps[start][0], initial, inputs)
        assert all((rows[j+1].u, rows[j+1].cancellation//rows[j].cancellation) == (x, g)
                   for j, (_, x, g) in enumerate(steps[start:]))
        totals['alternative' if alternative else 'offset_zero' if offset == 0 else 'restarted'] += 1
        if not alternative:
            assert rows[0].v == q
            assert [(s.u, s.v) for s in rows[:-1]] == [r[2:] for r in states]
        stats = inspect(inputs, rows)
        for key, value in stats.items():
            totals[('alt_' if alternative else '')+key] += value

    census(limit, observe=observe, indexed=True)
    return totals


if __name__ == '__main__':
    print(dict(replay()))

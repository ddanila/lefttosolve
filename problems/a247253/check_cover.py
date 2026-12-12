"""Finite test of Yellowstone.UniformCover, independent of the Lean proof."""
import argparse
from collections import defaultdict
from math import gcd

INITIAL = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7]


def factors(x):
    """Yield each prime factor once."""
    d = 2
    while d * d <= x:
        if x % d == 0:
            yield d
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        yield x


def check(p, r, history):
    # The union of multiples of these bases below p is exactly the set
    # sharing a factor with every preceding term considered so far.
    bases = {r}
    count = 0
    for value, previous in reversed(history):
        if value <= p:
            continue
        count += 1
        bases = {b * q for b in bases
                 for q in ([1] if gcd(b, previous) > 1 else factors(previous))
                 if b * q < p}
        if not bases:
            break
    for b in bases:
        for s in range(b, p, b):
            if s not in INITIAL:
                raise ValueError(f"insufficient witnesses for {p=}, {r=}, {s=}")
    return count


def run(n):
    if n < len(INITIAL):
        raise ValueError("need at least 15 terms")
    terms = [1, 2, 3]
    used = set(terms)
    low = defaultdict(lambda: 1)
    seen = {2, 3}
    largest = 3
    history = defaultdict(list)
    entries = []
    for i in range(3, n):
        driver, prev = terms[-2:]
        candidates = []
        for r in factors(driver):
            # Only used values can be skipped permanently.
            while r * low[r] in used:
                low[r] += 1
            candidate = r * low[r]
            while candidate in used or gcd(candidate, prev) > 1:
                candidate += r
            candidates.append(candidate)
        v = min(candidates)
        for p in factors(v):
            if p in seen:
                continue
            r = v // p
            if r not in seen or driver % r or p <= largest:
                raise ValueError(f"unexpected entrance at term {i+1}")
            if p > 7:
                entries.append((i, p, check(p, r, history[r])))
            seen.add(p)
            largest = p
        # Restrict to earlier choices also divisible by r. This suffices
        # when the test succeeds, but a failure would need a wider search.
        for r in factors(gcd(v, driver)):
            history[r].append((v, prev))
        used.add(v)
        terms.append(v)
    if terms[:15] != INITIAL:
        raise ValueError("prefix mismatch")
    for i, p, _ in entries:
        if i + 2 < n and terms[i + 2] != p:
            raise ValueError(f"delay for {p=}")
    print(f"{n} terms, {len(entries)} entrances above 7, "
          f"largest prime {max(seen)}, "
          f"most witnesses {max((k for _, _, k in entries), default=0)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="?", type=int, default=250000)
    run(parser.parse_args().terms)

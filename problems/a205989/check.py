"""Cross-check ShortCover.lean by enumerating complete remainder orbits."""
from math import gcd, isqrt, prod


def orbit(k):
    seen = set()
    r = 1 % k
    while r not in seen:
        seen.add(r)
        r = 10 * r % k
    return seen


def component_totients(k):
    for p in range(2, isqrt(k) + 1):
        if k % p:
            continue
        power = 1
        while k % p == 0:
            power *= p
            k //= p
        yield power - power // p
    if k > 1:
        yield k - 1


def residue_test(count, k, bound, *, scale=None):
    """Determine the index by modular exponentiation, independently of orbit()."""
    phi = prod(component_totients(k))
    divisors = {d for i in range(1, isqrt(phi) + 1) if phi % i == 0
                for d in (i, phi // i)}
    order = min(d for d in divisors if pow(10, d, k) == 1 % k)
    index = phi // order
    if (2 * index) % (1 << len(list(component_totients(k)))):
        raise ValueError(f"Index divisibility failed at {k=}, {index=}")
    if scale is None:
        prefix, shift = set(), 1
        if index >= bound:
            return False, None
    else:
        prefix = {count * (10**i % (scale*k)) // (scale*k) for i in range(4)}
        shift = 10000 // scale
    if scale is not None and scale * index > 14:
        return False, None
    powers = {pow(w, index, k) for w in range(k) if gcd(w, k) == 1}
    allowed = {shift * 10**e * x % k for x in powers for e in range(index)}
    for a in range(count):
        if a in prefix:
            continue
        first = (a*k + count - 1) // count
        if not any(r in allowed and count*r // k == a for r in range(first, first+bound)):
            return False, index
    return True, index


def check(n):
    count = 10**n
    covers = set()
    split = []
    indices = [0]*4
    tested = shifted = removed = 0
    all_covers = set()
    for k in range(1, 14 * count):
        bound = 4 if k < 4 * count else 14
        if n == 1 and bound == 14 and gcd(k, 10) != 1:
            continue
        residues = orbit(k)
        covered = len({count * r // k for r in residues}) == count
        if gcd(k, 10) == 1:
            passed, index = residue_test(count, k, bound)
            if passed != covered:
                raise ValueError(f"Residue criterion failed at {n=}, {k=}")
            tested += 1
            if passed and bound == 4:
                indices[index] += 1
        if n >= 2:
            d = gcd(k, 10000)
            passed, index = False, None
            if d in (1, 2, 4, 5, 8, 10):
                passed, index = residue_test(count, k // d, 14, scale=d)
            if passed != covered:
                raise ValueError(f"Shifted criterion failed at {n=}, {k=}, {d=}")
            if passed:
                support = len(list(component_totients(k)))
                if support > 4 or (support == 4 and (d, index) not in ((1, 8), (2, 4))):
                    raise ValueError(f"Prime count failed at {n=}, {k=}, {d=}, {index=}")
                if d > 1 and index == 1:
                    if k // d not in all_covers:
                        raise ValueError(f"Removal failed at {n=}, {k=}, {d=}")
                    removed += 1
                if (d == 4 and index in (2, 3)) or (d == 5 and index == 2):
                    smaller = k // d if d == 4 else 2 * (k // d)
                    if smaller not in all_covers:
                        raise ValueError(f"Decimal-factor transfer failed at {n=}, {k=}")
                if d == 2 and k > 4*count and k // 2 not in all_covers:
                    q = k // 2
                    powers = orbit(q)
                    if q - 5 in powers or (index == 2 and q - 1 not in powers):
                        raise ValueError(f"Reflection failed at {n=}, {k=}, {index=}")
                short = 400*k < 2393*count if n >= 3 else 5*k < 29*count
                if d == 2 and ((index == 2 and short) or (index == 3 and k < 8*count)):
                    if k // 2 not in all_covers:
                        raise ValueError(f"Shift by five failed at {n=}, {k=}, {index=}")
                if not all_covers and short and d != 1:
                    raise ValueError(f"Least coprimality failed at {n=}, {k=}")
                if not all_covers and not (
                        (d == 1 and 1 <= index <= 13)
                        or (d == 2 and 2 <= index <= 6)):
                    raise ValueError(f"Least split failed at {n=}, {k=}")
                all_covers.add(k)
            shifted += 1
        if bound == 14:
            continue
        if covered:
            covers.add(k)
            if k % 2:
                parts = list(component_totients(k))
                if gcd(k, 10) != 1 or len(parts) not in (1, 2):
                    raise ValueError(f"Odd classification failed at {n=}, {k=}")
                if len(parts) == 2:
                    u, v = parts
                    if gcd(u, v) != 2 or 2 * len(residues) != u * v:
                        raise ValueError(f"Order failed at {n=}, {k=}")
                    split.append(k)
            if k % 2 == 0 and k // 2 not in covers:
                raise ValueError(f"Halving failed at {n=}, {k=}")
        if k >= 2 * count:
            continue
        p = next((d for d in range(2, isqrt(k) + 1) if k % d == 0), k)
        rest, m = k, 0
        while p > 1 and rest % p == 0:
            rest //= p
            m += 1
        predicted = (gcd(k, 10) == 1 and rest == 1 and m > 0
                     and 2 * count < k + p and len(residues) == k - k // p)
        if predicted != covered:
            raise ValueError(f"Criterion failed at {n=}, {k=}")
        if covered and m >= 2 and not (
                2 * count < (p + 1)**m and m < (2 * count).bit_length()):
            raise ValueError(f"Root bound failed at {n=}, {k=}")
    if covers and gcd(min(covers), 10) != 1:
        raise ValueError(f"Least denominator failed at {n=}")
    short = sum(k < 2 * count for k in covers)
    even = sum(k % 2 == 0 for k in covers)
    print(f"{n=}: {tested} coprime tests and {shifted} shifted tests below 14N, {short} covers below 2N, {even} even covers below 4N, {split=}, index counts {indices[1:]}, {removed} full-orbit removals")


if __name__ == "__main__":
    for length in (1, 2, 3):
        check(length)

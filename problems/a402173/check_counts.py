"""Check prime counts and sample the singular series for A402173."""

from math import exp, fsum, isqrt, log1p


def prime_flags(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return flags


def forbidden_count(p):
    return sum(
        any(value % p == 0 for value in (r, r + 2, 2 * r + 1, 2 * r + 3))
        for r in range(p)
    )


def main():
    expected = (1, 2, 4, 10, 29, 144, 752)
    flags = prime_flags(2 * 10 ** len(expected) + 1)
    assert forbidden_count(2) == 1
    assert forbidden_count(3) == 2
    assert all(forbidden_count(p) == 4 for p in range(5, 1000) if flags[p])

    count = 0
    for exponent, target in enumerate(expected, start=1):
        for p in range(max(2, 10 ** (exponent - 1)), 10 ** exponent):
            if flags[p] and flags[p + 2] and flags[2 * p + 1] and flags[2 * p + 3]:
                count += 1
        assert count == target, (exponent, count)
        print(f"{exponent}: {count}")

    cutoff = 10 ** len(expected)
    log_product = fsum(
        log1p(-(1 if p == 2 else 2 if p == 3 else 4) / p) - 4 * log1p(-1 / p)
        for p in range(2, cutoff + 1)
        if flags[p]
    )
    print(f"Singular series through {cutoff}: {exp(log_product):.10f}")


if __name__ == "__main__":
    main()

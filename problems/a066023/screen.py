"""Screen A066023 by combining seventh roots over cyclotomic prime powers."""

from collections import Counter
import subprocess


def cyclotomic_roots(n, modulus, factors):
    roots = [0]
    partial = 1
    for prime, exponent in Counter(factors).items():
        part = prime ** exponent
        # The factor 7 has exponent one. All other roots are simple.
        choices = {pow(n, i, part) for i in range(1, 14, 2)}
        assert len(choices) == (1 if prime == 7 else 7)
        inverse = pow(partial, -1, part)
        roots = [
            root + partial * ((choice - root) * inverse % part)
            for root in roots
            for choice in choices
        ]
        partial *= part
    assert partial == modulus
    return roots


def main():
    tested = 0
    interval_hits = 0
    for start in range(51, 10_001, 100):
        ns = range(start, min(start + 100, 10_001))
        full_moduli = [n**7 + 1 for n in ns]
        moduli = [full // (n + 1) for n, full in zip(ns, full_moduli, strict=True)]
        lines = subprocess.check_output(
            ["factor", *map(str, moduli)], text=True
        ).splitlines()
        for n, full, modulus, line in zip(ns, full_moduli, moduli, lines, strict=True):
            value, _, factors = line.partition(":")
            assert int(value) == modulus and modulus > n**3
            roots = cyclotomic_roots(n, modulus, map(int, factors.split()))
            for m in roots:
                if n < m < n**3:
                    interval_hits += 1
                    if pow(m, 7, full) == full - 1:
                        raise SystemExit(f"counterexample: {n=} {m=}")
                    print(f"Cyclotomic-only root: {n=} {m=}, residue modulo n+1: {pow(m, 7, n+1)}")
            tested += len(roots)
    print(f"Checked {tested:,} roots for 51 <= n <= 10000, including {interval_hits:,} in the target intervals.")


if __name__ == "__main__":
    main()

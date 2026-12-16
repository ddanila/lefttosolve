# The two block starts cannot meet

[A214444](https://oeis.org/A214444) starts at the square of 0 and
[A214451](https://oeis.org/A214451) at the square of 1. The conjecture
asks whether the greedy block lengths eventually agree after a shift.

Let a block start at the square of $s$ and have positive length $L$.
Six times its mean is

$$6s(s+L-1)+(L-1)(2L-1).$$

An integral mean requires $L$ odd by parity and $3\nmid L$ by reduction
modulo 3. Length one gives a square, so a prime mean requires $L\ge5$.
Even the first five squares starting from zero have mean 6, hence the
prime is odd. Exactly the odd entries contribute to the sum modulo 2.
In an odd-length block their number is $(L-1)/2+(s\bmod 2)$. It must be
odd because both the mean and length are odd. Consequently

$$2s+L\equiv3\pmod4,\qquad s+L\equiv3-s\pmod4.$$

The first sequence stays in residues 0 and 3, the second in 1 and 2.
This remains true if a start has no admissible length, since the Lean
definition then returns zero and the start stays fixed.

No two block starts coincide, even allowing different indices. If the
tails agree and the first common length is positive, their starts have
the same parity by the first congruence. Their difference must therefore
be 2 modulo 4 and must stay constant because they advance by equal
lengths. The other possibility is two stationary tails. The invariant
does not rule out either case.

## Table check

Run from the repository root with the published tables.

```sh
curl -fsS https://oeis.org/A214444/b214444.txt -o /tmp/b214444
curl -fsS https://oeis.org/A214451/b214451.txt -o /tmp/b214451
scripts/capped.sh python3 problems/a214444/check.py /tmp/b214444 /tmp/b214451
```

The December 16 run verified all 73 and 10,000 rows respectively,
including minimality, and returned next starts 2,291 and 746,793.

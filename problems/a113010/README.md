# A113010 fixed points

[The remaining witness](https://lefttosolve.com/p/OeisA113010.conjecture.R1.H1)
requires k ≥ 3 and a power kˢ with exactly k digits and digit sum s.
For each k the eligible powers lie in [10ᵏ⁻¹, 10ᵏ). Starting with a
logarithmic estimate, the search divides by k until strictly below the
interval, then multiplies by k until entering or skipping it. Each division
is exact because the running value is a power and 1 is below the lower
endpoint. This also handles bases below 10 that can have multiple powers
in the interval.

Digit sum preserves residues modulo 9. Of 22,181 pairs through k = 100,000,
2,482 pass that test. None have digit sum s. Any witness must therefore
have more than 100,000 digits, subject to this computational check.
The scan gives no bound on larger k and does not settle existence.

Run from the repository root with GMP development headers installed.

```sh
g++ -O3 -Wall -Wextra problems/a113010/search.cpp -o .oma/a113010 -lgmpxx -lgmp
scripts/capped.sh .oma/a113010
```

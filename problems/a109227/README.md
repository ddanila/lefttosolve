# A109227 — excluding short witnesses

[OEIS A109227](https://oeis.org/A109227) places a decimal 1 at each prime position through the n-th prime, with zeros elsewhere. The [remaining step](https://lefttosolve.com/p/OeisA109227.conjecture.R1.H1) asks for a prime term greater than 11 at an index other than 121.

For n > 2 the digit sum gives a(n) ≡ n modulo 3. In the alternating sum from the right, the 1 at position 2 contributes −1 and every other 1 contributes +1 because all later primes are odd. Thus a(n) ≡ n−2 modulo 11. Both divisors are smaller than a(n), so the two tests together exclude 13 residue classes modulo 33 by inclusion-exclusion.

## Finite search

The [GMP search](search.cpp) checks all 1,007 prime endpoints through 8,000. It matches all 168 rows of the published table. Of the 1,004 indices from 3 to 1,007 other than 121, the tests for 3 and 11 alone exclude 396. Taking a gcd with the product of all primes through 8,000 gives a proper divisor for 848 terms in total. For the other 156, 2^(a(n)−1) is **not equal to 1** modulo a(n), proving compositeness by Fermat's little theorem.

The only survivors after omitting a(1) = 1 were indices 2 and 121. The test makes no primality claim for survivors. The last endpoint was 7,993, so a new witness would have more than 7,992 decimal digits. The computation does not decide existence beyond the tested range.

Run from the repository root with GMP installed.

```sh
curl -fsSL https://oeis.org/A109227/b109227.txt -o .oma/a109227.txt
g++ -O3 -Wall -Wextra problems/a109227/search.cpp -lgmpxx -lgmp -o .oma/a109227
scripts/capped.sh /usr/bin/time -v .oma/a109227 < .oma/a109227.txt
```

The run took 59.11 seconds and peaked at 4,304 KiB. An independent check using trial division to enumerate primes and the recurrence a(n) = 10^(p_n−p_{n−1}) a(n−1) + 1 reproduced the gcd count and both residue tests.

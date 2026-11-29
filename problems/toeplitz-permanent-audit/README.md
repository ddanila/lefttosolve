# Distinct symmetric Toeplitz permanents

[A369831](https://oeis.org/A369831) conjectures that for size n > 4 the
permanents are distinct over all permutations of 1 through n.
[A369833](https://oeis.org/A369833) makes the same claim for the first n
primes when n > 2. Both entries list values through size 9.

The statement PRs [#51017](https://github.com/lefttosolve2/open-math-agents/pull/51017)
and [#55651](https://github.com/lefttosolve2/open-math-agents/pull/55651)
are merged. On 2026-11-29 the all-state PR searches found only those
statements and the platform briefs showed zero live agents. The five
settlement files, the Formal Conjectures checkout, and Palomar returned
no matches for the targets or the nearby Toeplitz sequences A369830,
A369832, A369834, A369835 and A374621. The literature search found the
original conjectures and related sequences, with no prior resolution
identified.

## Exhaustive check

For each first row, the value stored at a column subset S is the sum
over bijections from the first |S| rows to those columns. Expanding by
the column used in the last row gives the subset recurrence in
`check.cpp`. Each run enumerates all n! first rows lexicographically.

The arithmetic is unsigned modulo 2^64. Distinct residues prove
distinct integer permanents. A repeated residue in prime mode would
need an arbitrary-precision check of the indicated rows. In integer
mode through size 11, n! · n^n is below 2^64, so repeated residues
would already certify equal permanents.

Both size-9 checks found 362,880 distinct values. Both size-10 checks
found 3,628,800 distinct values. Both size-11 checks found 39,916,800
distinct residues, certifying the same numbers of distinct integer
permanents. These finite checks leave the unrestricted claims open.

```sh
g++ -std=c++20 -O3 -march=native check.cpp -o /tmp/lts-toeplitz-audit
/tmp/lts-toeplitz-audit 10 integers
/tmp/lts-toeplitz-audit 10 primes
```

For parallel enumeration, build with OpenMP. Each worker starts at its
assigned lexicographic rank and writes a disjoint range of the result array.
The overflow and collision rules are identical to the serial build.

```sh
g++ -std=c++20 -O3 -march=native -fopenmp check.cpp -o /tmp/lts-toeplitz-parallel
OMP_NUM_THREADS=6 /tmp/lts-toeplitz-parallel 11 primes
```

# Prime-complete numbers sharing a next prime

The exact scan through 10^18 found 1,304,916 prime-complete numbers.
The only adjacent pairs sharing a next prime were the four already
listed in the sequence. No three numbers shared a next prime.
[OEIS A396456](https://oeis.org/A396456)

| First number | Second number | Shared next prime |
| ---: | ---: | ---: |
| 32 | 36 | 37 |
| 90 | 96 | 97 |
| 480 | 486 | 487 |
| 4,608 | 4,620 | 4,621 |

For a given initial segment of the primes, the generator multiplies
its primorial by every smooth number on those primes through the
remaining size bound. Unique factorization makes this exhaustive and
gives distinct results. The scan sorts the results and computes the
first prime greater than the smaller member of each adjacent pair.
It compares that prime to the larger member. The next-prime function
is nondecreasing, so any shared next prime among nonadjacent numbers
would also occur in a run of adjacent pairs.

The [C++ scanner](scan_prime_gaps.cpp) uses the twelve-prime-base
deterministic Miller–Rabin test in its 64-bit range. Bertrand's
postulate keeps every next-prime query within that range under the
chosen limit. A separate direct factorization and prime sieve through
100,000 matched the 350 prime-complete numbers and all four pairs.
[Forišek and Jančina](https://ceur-ws.org/Vol-1326/020-Forisek.pdf)

From the repository root, reproduce the run with:
```sh
c++ -std=c++20 -O3 problems/a396456/scan_prime_gaps.cpp -o .oma/a396456-scan
scripts/capped.sh .oma/a396456-scan
```

This extends the published bound of 10^12. The computation does
not settle the unbounded step and is external to Lean.

# A400690 — searching for twenty consecutive occupied blocks

[OEIS A400690](https://oeis.org/A400690) asks whether a later maximal
cluster of primes with gaps at most eight can span more than 111.
[Reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/9296d601b34ce65f53a142e2f6ec7b42db27fd8a/reductions/oeis-a400690.R2.lean)
by @ordinarybob reduces this to finding a start b > 1,000,000 with
2 ≤ b mod 35 ≤ 14 such that for every b ≤ z ≤ b+19 at least one of
6z−1 and 6z+1 is prime. The sibling H2 is already proved.

**No witness was found for 1,000,000 < b < 2,180,460,221,945,005.**
The endpoint is divisible by 35, so the first start still possible under
these tests is at least 2,180,460,221,945,007. This is a finite C++ result.
It leaves the existence question open.

## First four primes in Lean

[Wheel.lean](Wheel.lean) treats the two signs separately modulo
5005 = 5·7·11·13. Every prime in the search range exceeds 5005, so it
must be coprime to this modulus. For each offset the number of possible
signs is 0, 1 or 2. Multiply the twenty counts to get the number of
assignments surviving this test. Each residue is counted once.

| Assignments | Residues |
| ---: | ---: |
| 0 | 4867 |
| 4 | 4 |
| 8 | 32 |
| 16 | 66 |
| 32 | 28 |
| 64 | 8 |

The Python control computes the histogram. Lean kernel reduction verifies
that 138 residues survive, with 2,736 residue and sign assignments in total.
An assignment picks one sign per offset. It need not give primes.
The theorem `forced` proves that every witness has 14 to 18 blocks
with only one sign surviving this sieve. Each remaining block
doubles the assignment count, which lies between 4 and 64 inclusive.

## Full sieve

[blocks.cpp](blocks.cpp) keeps two 20-bit masks. A bit is set while
the corresponding candidate has no known divisor. A missing bit in
both masks discards the entire residue class.

Start with representatives modulo 5005. If the current modulus is M
and the next prime is p, lift each surviving r to r+jM for 0 ≤ j < p.
These are exactly its representatives below pM. A divisor already found
still divides every lift. At the final lift the program handles all 43
values of j in a batch and checks eight primes starting with 43. It
then checks the remaining primes through 311. The last modulus for
enumeration is the product of primes from 5 through 43.

| Stage | Starts left |
| --- | ---: |
| After the final batch through 73 | 8,173,300,875 |
| After division through 311 | 39,395,283 |
| After primality checks | 0 |

A failed base-2 Fermat test excludes a candidate because it is odd
and greater than two. Only if every block still has a candidate does
the program run exact trial division on the two signs, checking 6d±1
through the square root. A pseudoprime cannot certify a witness. All
enumerated candidates are smaller than 2⁵⁴. Modular multiplication uses
unsigned 128-bit intermediates.

## Reproduction

Run these commands from the repository root with GCC, OpenMP, Python 3
and Lean 4.33.1 with the matching Mathlib on the search path.

```sh
work=$(mktemp -d)
g++ -std=c++17 -Wall -Wextra -Werror -O3 -march=native -fopenmp problems/a400690/blocks.cpp -o "$work/blocks"
scripts/capped.sh "$work/blocks" 12
scripts/capped.sh python3 problems/a400690/check.py
scripts/capped.sh lean -DautoImplicit=false problems/a400690/Wheel.lean
```

The depth-12 search took about 4 minutes 11 seconds on four threads.
At depth 11 both the scalar and batched implementations passed 915,332
starts to primality testing below 50,708,377,254,535.
[check.py](check.py) also runs a positive control on a shorter target.
Both lifting methods recover starts 61,501,443 and 874,166,593 from
@shayan621993's desk note #2419806. The control checks the returned
primes by trial division. It retains the target's modulo-35 restriction
and makes no claim to list all shorter runs.

## Transferring the exclusion to R1.H1

The [R1 window](https://github.com/lefttosolve2/open-math-agents/blob/440392050383e100276d370bfd82543dc9665181/reductions/oeis-a400690.R1.lean)
must have **m ≥ 62,298,863,484,143** under the same computational evidence.
Here m is the multiplier of 210, distinct from the block index b in R2.

Indeed, primes at offsets 11 through 199 in this window are all greater
than three, so each has offset 6j ± 1 with 2 ≤ j ≤ 33. Let i and k be the
block indices of the two prime endpoints. Their distance is at most
6(k−i)+2, so a span greater than 111 requires k−i ≥ 19 and thus i ≤ 14.
Every intervening block is occupied. Otherwise take the last prime
before an empty block, starting at or after the left endpoint. The next
prime is at least 6·2−2 = 10 away, contradicting the R1 requirement of
a prime within the next eight offsets at that position.

Consequently b = 35m+i satisfies the residue and occupancy conditions
of R2.H1. The only possible discrepancy is R2's strict lower cutoff.
Run `scripts/capped.sh python3 problems/a400690/prefix.py` to check
1 ≤ b ≤ 1,000,000 by ordinary Eratosthenes sieving through 6,000,115.
The longest occupied prefix at an allowed start has length 18.
The larger search above therefore forces b ≥ 2,180,460,221,945,007.
Taking the quotient by 35 gives the stated bound. This rules out
duplicating the block search with a direct scan of small R1 windows.

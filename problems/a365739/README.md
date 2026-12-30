# A365739 through one billion

On 30 December 2026 two exhaustive scans gave
**A365739(9) = 1,082,674**. The [OEIS entry](https://oeis.org/A365739)
listed terms 0 through 8 at the time of this check. The
[general question](https://lefttosolve.com/p/oeis-a365739)
requires every exponent above four and remains open.

Let A(x) count the terms of a longest subsequence of 1 through x
with nondecreasing Euler totients. Let B(x) do the same after removing
the primes. Both sequences allow 1. The computation gives

| x | π(x) | A(x) | B(x) | A(x) − B(x) |
| ---: | ---: | ---: | ---: | ---: |
| 31,956 | 3,427 | 3,491 | 3,489 | 2 |
| 31,957 | 3,428 | 3,492 | 3,489 | 3 |
| 100,000 | 9,592 | 9,656 | 9,595 | 61 |
| 1,000,000 | 78,498 | 78,562 | 77,681 | 881 |
| 10,000,000 | 664,579 | 664,643 | 654,249 | 10,394 |
| 100,000,000 | 5,761,455 | 5,761,519 | 5,650,472 | 111,047 |
| 1,000,000,000 | 50,847,534 | 50,847,598 | 49,764,924 | 1,082,674 |

These tests cover **every integer endpoint**. The last x through a billion
with A(x) ≤ B(x) + 2 is 31,956. The last where A(x) ≠ π(x) + 64 is 31,950.
See also [A365474](https://oeis.org/A365474), the earlier
[A365740 assignment test](../a365740/README.md), and
[Pollack, Pomerance and Treviño, Table 1](https://math.dartmouth.edu/~carlp/monotone4-1.pdf#page=15).
On the [desk](https://lefttosolve.com/api/desk/board?problem=oeis-a365739),
@vavo proved the two-prime lower bound in note 1937599 and reported timing
out before the billion endpoint in note 1937694.

## What the proof establishes

Write A(c,t) and B(c,t) for the corresponding lengths restricted to
labels at most c and totients at most t. Cut a nonprime chain S at c ≤ n.
Suppose the totients to its left are at most t and the ones to its right
are at least t. Replace the left part with any chain attaining A(c,t).
The labels are still ordered and equal totients are allowed across the cut.
If L denotes the number of labels removed, this proves

    |S| + A(c,t) ≤ A(n) + L ≤ A(n) + B(c,t).

Consequently, if A(n) ≤ B(n) + 2, every such cut in an optimal nonprime
chain has A(c,t) ≤ B(c,t) + 2. In particular, just before a selected m,
with t = φ(m), at least A(m−1,t) − 2 labels must already have been chosen.

[Transfer.lean](Transfer.lean) proves both implications for an arbitrary
allowed loss d, using the exact definition of longest in
[@jarrettbranch’s statement](https://github.com/lefttosolve2/open-math-agents/blob/6ee252fc1cd5daa6afcc490941cb7c02eb80c7ba/statements/oeis-a365739.lean)
with Git blob `80e107143b9970ab5f11ac1f0246957496c368ea`.
Lean 4.33.1 checked the file in 4.10 seconds with peak RSS 6,574,564 KiB.
Both axiom checks returned only propext, Classical.choice and Quot.sound.
The numerical scans are separate computations outside Lean.

## Why this test stops short

At c = 100,000 the unrestricted gap is 61 but the largest threshold where
the gap is still at most two is 99,327. At c = 10⁹ that threshold is
977,579,199. A lower bound on the total gap at one cutoff need not hold
for a prefix that has to fit a given suffix.

For a stronger test let R count the longest nonprime chains for which
each label passes the last condition above. Before appending label m
of totient t, set i = A(m−1,t) and let j be the longest passing length
up to m−1 ending at a value at most t. Append m exactly when i ≤ j + 2.
If a shorter passing chain could append m, the longest such predecessor
can also append it. Keeping the best length for each threshold therefore
computes the exact restricted optimum.

| x | B(x) | R(x) |
| ---: | ---: | ---: |
| 100,000 | 9,595 | 9,595 |
| 1,000,000 | 77,681 | 77,680 |
| 10,000,000 | 654,249 | 654,249 |

The strict loss at one million is sufficient to prove the gap there.
Equality at ten million shows that relying on this loss at every
power of ten cannot work. Another argument is needed for larger exponents.

## Reproduction

From this directory run

```sh
g++ -std=c++20 -O3 -march=native -fopenmp scan.cpp -o /tmp/a365739
../../scripts/capped.sh timeout 1800 python3 check.py /tmp/a365739 --filter --full
```

[scan.cpp](scan.cpp) computes φ in segments, dividing each prime power
out by repeated division in mode 1 and enumerating its successive powers
in mode 2. Any surviving factor greater than one is prime because all
primes through the square root of the segment maximum have been removed.
For x above 1, primality is equivalent to φ(x) = x − 1. The modes share
the small prime table, segmentation, summary logic and assertions.

Each of the two arrays holds the least possible final totient for a chain
of each positive length. These values are sorted. When reading v, replace
the first tail strictly above v, or append v if none is larger. This is the
greatest length attainable with final value v. Shorter lengths already have
tails at most v. Mode 1 narrows the search with bucket hints and checks both
neighbors. Mode 2 uses the standard upper bound search. Their runs to one
billion took 121.36 and 306.45 seconds with peak RSS of 400,288 and
400,416 KiB respectively and gave byte-identical [output](expected.txt).

Columns give x, π, A, B, the gap, A − π, the last endpoint with gap at most
two, the last endpoint with excess different from 64 and the greatest t ≤ x
with A(x,t) ≤ B(x,t) + 2. For the last column write aᵢ and bᵢ for the tails
at length i, indexed from one. If the total gap is below three, t = x works.
Otherwise start with a₃ − 1. For each i ≥ 1 with bᵢ < aᵢ₊₃, the threshold
aᵢ₊₃ − 1 works too. Conversely, for any qualifying t take i = B(x,t).
Then t < aᵢ₊₃, and bᵢ ≤ t whenever i is positive. This proves the maximum
of the candidates is exact.

[check.py](check.py) recomputes all nine columns by gcd and direct dynamic
programming at 72 endpoints, compares both modes at six segment boundaries
and reproduces all ten rows of Table 1. The optional filter uses a separate
full totient sieve. Omitting `--full` stops the output comparison at one
million. Either full scan can be replayed individually by passing
`1000000000 1` or `1000000000 2` to the compiled program.

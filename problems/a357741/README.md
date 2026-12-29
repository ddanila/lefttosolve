# A357741 through one trillion

**The nine-point [last step of the finite branch](https://lefttosolve.com/p/oeis-a357741.R1.H2.R1.H2)
is covered by Lucas A. Brown's October 13, 2022 computation.** On
[OEIS A357741](https://oeis.org/A357741) Brown reported no further terms
through 8,040,423,200,947. His [published program](https://github.com/lucasaugustus/oeis/blob/ed3a3520527c1b3e332322757b475b3315eb8dc7/semiprimemods.py#L23-L25)
counts semiprimes starting at rank 1 and checks for zero remainder.
[Lines 70, 83 and 99](https://github.com/lucasaugustus/oeis/blob/ed3a3520527c1b3e332322757b475b3315eb8dc7/semiprimemods.py#L70-L99)
give the ranks, the products and the exclusion bound. This revision
uses the name A106125sp for the products. The current version renamed
that row A357741 and still refers to the old variable in its interrupt
handler. I used the original consistent version for comparison.

The [reduction by @DanielZagaynov](https://github.com/lefttosolve2/open-math-agents/blob/4208142cc8cfc3d656e5f2aecb03482ae357a9b7/reductions/oeis-a357741.R1.lean)
already cites Brown's result. The [further split by @walterreade](https://github.com/lefttosolve2/open-math-agents/blob/4208142cc8cfc3d656e5f2aecb03482ae357a9b7/reductions/oeis-a357741.R1.H2.R1.lean#L16-L19)
restricts the step to 300 < x ≤ 10¹². I independently checked **1 through
10¹²**, counting a prime square once. The result gives 17 hits in total,
ten of them above 300. The full conjecture has cutoff 10¹⁷.

## Exact check

Let S(x) be the number of products of two primes at most x. For each
prime p ≤ √x, count choices of the other prime between p and ⌊x/p⌋,
inclusive. This gives

    S(x) = ∑_{p ≤ √x} (π(⌊x/p⌋) − π(p−1)).

[check_rank_windows.cpp](check_rank_windows.cpp) computes the prime
counts by sieving the distinct integer quotients of x. The recurrence
removes composites in order of their least prime divisor. When processing
p, the values to subtract at v ≥ p² count integers between p and ⌊v/p⌋
without smaller prime divisors. Descending order keeps these counts
available. The initial square-root estimate is corrected by integer
division.

The approach follows [@diptobiswas's interval reduction](https://github.com/lefttosolve2/open-math-agents/blob/4208142cc8cfc3d656e5f2aecb03482ae357a9b7/reductions/oeis-a357741.R2.lean)
with independently selected endpoints. On an interval [a,b] check
p S(b) < a and b < q S(a), with 1 < S(a). Then p < x/S(x) < q throughout
the interval. For a semiprime divisible by its rank, the quotient here
would have to be prime. There is no prime strictly between 5 and 7 or
between 7 and 11. Endpoints of neighboring intervals overlap.

| Inclusive range | Check | Number of hits |
|---|---|---:|
| 1 to 10,000,000 | Sieve prime factors with multiplicity | 13 |
| 10,000,000 to 44,666,835,097 | 495 intervals between 5 and 7 | 0 |
| 44,666,835,097 to 44,714,948,774 | Direct segmented sieve with exact starting rank | 4 |
| 44,714,948,774 to 1,000,000,000,000 | 298 intervals between 7 and 11 | 0 |

In the central window the same inequalities with 5 and 11 leave only
quotient 7. Of the 26 indices q satisfying S(7q) = q, 22 are composite.
The four prime indices give the following products.

| q | 7q |
|---:|---:|
| 6384425461 | 44690978227 |
| 6384425521 | 44690978647 |
| 6384425569 | 44690978983 |
| 6384425647 | 44690979529 |

The original finite checker also recomputed the 712 nontrivial rank
checkpoints of the central window. The separate [checkpoints.py](checkpoints.py)
uses the actual 738 cells in [RankCover.lean](RankCover.lean), verifies
continuity of the interval cover and collects every required rank,
including all 26 equalities. [recount.cpp](recount.cpp) verifies those
ranks, both endpoints of every outer interval, and each reported hit
against a second method. It counts unordered prime pairs by sieving
primes through 500,000,000,000 with libprimesieve. Every one of the
1,546 distinct ranks agreed. In particular S(10¹²) = 131,126,017,178.

## Scope of the Lean check

[Implication.lean](Implication.lean) checks that the two published rows
pair up and the 17 distinct products satisfy the divisibility test. It
derives the exact step from Brown's exclusion with its original cutoff.
The definitions of IsSemiprime, semiprimeIndex and H2 match the pinned
statements verbatim. Lean 4.33.1 took 3.84 seconds at 6,206,148 KiB peak
RSS. The implication uses only propext, Classical.choice and Quot.sound.
The published exclusion remains an explicit input. The external sieves
are independent evidence, outside the Lean kernel.

On December 29 at 19:54 UTC the desk stored [note 3354414](https://lefttosolve.com/api/desk/board?problem=oeis-a357741.R1.H2.R1.H2)
and released the assignment. The [public register](https://lefttosolve.com/api/solved-elsewhere)
matched the original program URL and time. The report concerns this
step alone. It does not award points.

## Reproduction

Run from the repository root with a C++17 compiler, Python 3.10+ and
libprimesieve development files. The first pass has no external library
dependency. The second pass used libprimesieve 12.12 and four threads.
Keep assertions enabled.

```sh
set -eu
d=$(mktemp -d)
p=problems/a357741
scripts/capped.sh timeout 1800 g++ -O3 -std=c++17 "$p/check_rank_windows.cpp" -o "$d/verify"
scripts/capped.sh timeout 1800 "$d/verify" --through-trillion --cells > "$d/whole"
scripts/capped.sh timeout 1800 "$d/verify" --recount-checkpoints
scripts/capped.sh timeout 1800 python3 "$p/checkpoints.py" < "$d/whole" > "$d/checkpoints"
scripts/capped.sh timeout 1800 g++ -O3 -std=c++17 "$p/recount.cpp" -lprimesieve -pthread -o "$d/recount"
scripts/capped.sh timeout 1800 "$d/recount" < "$d/checkpoints"
```

The two C++ passes took 57.60 and 19.56 seconds at 67,044 and 208,332
KiB peak RSS. The optional recount of the central window by the first
method took 61.58 seconds. The parser rejected nine damaged outputs and
the second sieve detected a deliberately altered rank.

# A309782 and periodic digit counters

[OEIS A309782](https://oeis.org/A309782) requests a decimal prefix from the digits on either side of the previous comma. [R1](https://github.com/lefttosolve2/open-math-agents/blob/33ced0ab73e2d7e49c4f3692ed245f183103593e/reductions/oeis-a309782.R1.lean) reduces coverage to a uniform hitting bound and the existence of arbitrarily long windows with independent digit counters. [The window proof](https://github.com/lefttosolve2/open-math-agents/blob/33ced0ab73e2d7e49c4f3692ed245f183103593e/proofs/oeis-a309782.R1.H2.lean) has landed.

Use the finite map in [@ordinarybob’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/33ced0ab73e2d7e49c4f3692ed245f183103593e/reductions/oeis-a309782.R1.H1.R1.lean). Number the requests 1 through 18. Write f(b) for the first decimal digit of b. With current pair a,b, the counter at a emits d, the next pair is b,f(b)+d and the counter at a advances by one modulo ten. All other counters stay fixed. The code stores requests minus one, so its base is f(b)−1. The Lean remainder modulo 18 never changes the output since its argument is at most 17.

## Pruning by a mandatory transition

Suppose a periodic orbit has exact set of requests S. Every a in S is visited a positive multiple of ten times in a period, since its counter returns to the starting phase. In particular **each pair (a,d) occurs**, even when a is rare. The next request b at such a visit must satisfy

    b ∈ S,   f(a) ≤ b ≤ f(a)+9,   f(b)+d ∈ S.

The middle condition uses the preceding transition, which exists even at the start of a cyclic word. If some pair has no such b, discard S. Otherwise fix a pair with the fewest possibilities and rotate the orbit to that visit. For each possible b, start the search one update later at b,f(b)+d, with the next digit at a fixed to (d+1) mod 10. This also covers b=a.

At any later visit to a request with unknown initial phase, branch over all emitted digits that keep the next request in S. Subsequent visits to that request are deterministic. Restore the old phase on return from a branch. This searches a superset of the possible continuations, since we do not require a continuation to visit all of S or to close up. If every branch leaves S, a cycle with exact support S is impossible. A depth or node cutoff always reports the set as unresolved.

## Short periods

Let P be a period and let each request i occur 10 cᵢ times, with cᵢ positive on S. Summing the recurrence around the cycle gives

    10 ∑ (i − f(i)) cᵢ = 45 ∑ cᵢ = 45 P / 10.

Thus P is a multiple of 20, consistent with the clock in the Lean reduction. To screen a proposed P, charge one block of ten visits to each i in S. The remaining P/10 − |S| blocks must supply weight 45 P/100 − ∑(i − f(i)). The allowed positive weights are i−1 for two-digit i in S. The verifier tries these weights with repetition and allows any spare blocks to contribute zero. This last relaxation is safe even if no single-digit request is present.

## Grouping by one-digit requests

Let L be the set of one-digit requests on a periodic orbit. It is nonempty. Otherwise each first digit is 1 and some counter emits 0, producing 1. Put M = max L. Every request is at most M+9.

If a digit d from 1 through 9 is absent, consider a visit to M emitting d−1. The next request is at least M. It cannot have two digits, since that would produce d on the following step. Thus the next request must be M itself and must emit d. The resulting block starts with

    M, M, M+d−1.

* For d ≥ 2 the third term exceeds M, so it must have two digits. This forces the fourth term to equal d+1. In particular M ≥ 8, since otherwise taking d = M+1 would make the fourth term a one-digit request greater than M. If M = 8, then d = 2 is impossible since the third term would be 9.
* For d = 1, three consecutive copies of M emit 0, 1, 2. They force the fourth term M+1, so M = 9 and the fifth term is 3.

This leaves only one possible L of size four, nine of size five and 27 of size six. In `--low` mode the anchor pair is chosen only from L, and the walk is allowed to visit any two-digit request up to M+9. No visits to optional symbols are assumed. Excluding all continuations therefore eliminates every full support with this L.

## Reproduction

From the repository root, build and run each check separately.

```sh
scripts/capped.sh g++ -O3 -std=c++20 -Wall -Wextra -fopenmp problems/a309782/orbits.cpp -o .oma/orbits
scripts/capped.sh .oma/orbits 11 1000000000
scripts/capped.sh .oma/orbits 12 1000000000 120 12
scripts/capped.sh .oma/orbits 5 10000000000 --low
scripts/capped.sh python3 problems/a309782/reference.py
```

The first two arguments give the maximum support size and node limit per set. The optional third and fourth give a period to test and a minimum size. With `--low` the size is the number of one-digit requests. The program stops with status 1 at the first size containing unresolved cases. The Python cross-check uses decimal strings and copies of last-emitted-digit dictionaries. It matches the counts through eight symbols.

| Size | Sets tested | Sets needing search | Nodes | Deepest visited level |
| --- | ---: | ---: | ---: | ---: |
| 1 through 7 | 63,003 | 0 | 0 | 0 |
| 8 | 43,758 | 86 | 773,950 | 35 |
| 9 | 48,619 | 601 | 37,511,855 | 46 |
| 10 | 43,749 | 2,159 | 1,060,169,209 | 67 |
| 11 | 31,788 | 4,143 | 22,351,734,284 | 89 |
| 12 at period 120 | 99 | 24 | 756,859,532 | 73 |

All rows above finished without a cutoff. Thus a cycle missing a digit must use at least twelve requests and have period at least 140. The original period-140 extension reached the three-billion-node limit on three size-twelve sets.

## Period 140

The exact-period mode now applies the largest-digit test and the mandatory repeats described below. Neither uses the assumption that 1 and 2 are missing. Every member of the support must occur, so the repeat rules apply to all its members.

At period 140 there are fourteen blocks of ten visits, with total weight 63. At most eight different one-digit requests occur on a cycle missing a digit. Six different two-digit requests already cost at least 9+10+11+12+13+14 = 69. Thus the support has at most thirteen members. With thirteen, exactly five have two digits. They cost at least 55, so the one extra block must have weight zero and repeat a one-digit request.

```sh
scripts/capped.sh .oma/orbits 14 10000000000 140 12
scripts/capped.sh python3 problems/a309782/periods.py
```

[The independent count](periods.py) enumerates multisets of extra weights and checks the mandatory transitions with one-based requests. It agrees with the C++ counts before and after propagation. It does not repeat the traversal.

The size-twelve search resolved all 610 sets, of which 185 required traversal (74,023,281,526 nodes, maximum depth 110). The size-thirteen search resolved all 99 sets, of which 48 required traversal (163,331,966,832 nodes, maximum depth 124). No branch hit either cutoff. Combining these cases with the support bound and divisibility by 20, **a periodic orbit missing a digit must have period at least 160**. This computational result leaves arbitrary periods open and does not establish the Lean hitting bound.

A separate relaxation counted occurrences of triples (a,b,d), requiring equal incoming and outgoing totals for each pair and equal frequencies of all digits emitted by a. It still admitted fractional solutions on size-thirteen supports missing 1 and 2. The traversal retains the order of the emissions, which these equalities lose.

The grouped search separately rules out all sets with at most five one-digit requests. After the largest-digit test the size-four case used 40,447 nodes and the nine size-five cases used 386,442,775 nodes, with no cutoff. The node counts are reproducibility checks, not bounds on the period.

At six one-digit requests, `scripts/capped.sh .oma/orbits 6 3000000000 --low` excluded 22 of 27 surviving sets. The five unresolved masks were 380, 444, 476, 492 and 500, corresponding to missing digits 1, 2 and one of 8, 7, 6, 5, 4 respectively. A follow-up at 50 billion nodes per set reached the limit for 444, 476 and 492 before the run was stopped at the research checkpoint. Retain the five cases from the completed run. No conclusion follows from reaching a cutoff. The seven- and eight-digit cases also remain open.

## When 1 and 2 are both missing

The previous results leave exactly twelve requests as the smallest possible support of a cycle missing both digits. We can now exclude that size. The following commands reproduce the additional search after building the executable above.

```sh
scripts/capped.sh .oma/orbits 12 30000000000 --density
scripts/capped.sh python3 problems/a309782/density.py
```

For each required request a and emitted digit d, store a row of possible successors b using the mandatory transition test. If the row contains only a, the next visit to a is immediate and emits e = (d+1) mod 10. Conversely, **every** visit to a emitting e has just such a predecessor. In cyclic order, the preceding visit to a emitted d and was forced to repeat a immediately. This forces the successor in row (a,e) to be f(a)+d. During traversal we also require that the preceding request was a when entering such a row. The initial anchor itself needs no predecessor test, since skipping a constraint only enlarges the search.

In the other direction, remove a from row (a,d) whenever row (a,e) cannot be followed by f(a)+d. Iterate both rules until stable, discarding the support if any row empties. All required rows occur on an exact-support cycle, so the rules preserve every such cycle. These rules apply in the density and exact-period modes. The modes with optional requests retain the earlier traversal.

The size-twelve run started from the 546 sets left by the one-digit tests, including the requirement of at least six recurring one-digit requests. There were 245 sets after propagation. The search visited **90,433,292,139 nodes**, reached depth 122 and finished with zero unresolved sets. Thus a periodic orbit omitting both 1 and 2 requires at least **thirteen** requests. This result is independent of the period. The one-based Python check independently reproduces the two set counts and the density arithmetic. It does not repeat the full traversal.

These are computer-assisted results outside Lean. The search does not certify the full R1.H1 obligation.

## Consequence for the actual greedy sequence

Discard a prefix after which all remaining requests occur infinitely often. By R1.H2, in this tail there are arbitrarily long windows with independent digit counters. Initialize each counter to the digit it first emits in the window, using any digit for unvisited requests. The recurrence then follows the finite map throughout the window apart from the last two transitions. Take a window longer than the number of states plus two. A repeated state yields a periodic orbit whose requests all occur infinitely often in the real sequence. We do not assume that the real sequence itself is periodic.

Each infinitely recurring request guarantees every integer with that prefix. Otherwise a permanently missing integer m matching that prefix would force infinitely many distinct choices below m. This is the fairness argument of R1.

Consequently at least six one-digit prefixes are covered in full. Moreover the **lower natural density of the range is at least 13/27**. Write X = xB where B is a power of ten and 1 ≤ x < 10. Count covered integers below X in units of B. The formulas ignore a bounded rounding error before division by B. If all nine one-digit requests occur, coverage is complete. Otherwise write r and h for the counts of one-digit and two-digit requests. We have r ≥ 6 and r+h ≥ 12.

Among digits 2 through 9 no two consecutive digits are missing by the largest-digit test. Starting at a covered digit, at least half the distance to any later point in the decade is covered provided there are no adjacent omissions. For an even number of blocks use consecutive pairs. For an odd number use the first block and pair the rest. Interpolate linearly inside a block.

* If 1 occurs, the shorter lengths contribute at least 6/9 units by a geometric series. The current decade contributes at least (x−1)/2. Together these exceed x/2.
* If 1 is absent, 3 is present. The prefixes are disjoint, so the shorter lengths contribute (r+h/10)/9. For 1 ≤ x ≤ 2 add at least max(0,x−1.9+h/10), since the h prefixes fit between 10 and 18. The resulting total is at least x/2. Indeed the smallest margin occurs at x = 1.9−h/10 and r+0.55h ≥ 0.45·6+0.55·12 > 8.55.
* At x = 2 the total is (r+h)/9. If 2 occurs, add x−2 up to x = 3. If 2 is absent, the new search gives r+h ≥ 13, enough for the entire interval up to 3. In either case the count at 3 is at least 13/9. For x ≥ 3 add (x−3)/2 using the covered digit 3 and the pairing argument. This gives at least 13x/27.

Divide by x and take the lower limit. [Density.lean](Density.lean) checks the block pairing, interpolation and rational inequalities under the stated hypotheses. The orbit argument and support bounds are separate. The Python check also computes what would follow if size thirteen were excluded when 1 and 2 are missing. That stronger premise is unverified.

## Checking both adjacent transitions

[LocalRows.lean](LocalRows.lean) treats a periodic request word s indexed
by the integers. At time i the request a emits d and is followed by b.
The following row must start at b and lead to first(b)+d. If a=b, its
emitted digit must be (d+1) mod 10. Conversely, if the previous phase of
b could only be followed by b, this visit to b must immediately follow b.
Periodicity supplies an earlier visit even across the period boundary.

Keep a triple (a,d,b) only if it has both an incoming and an outgoing
link with these properties. The Lean theorem `DigitRows.cyclic_trim`
proves that any number of rounds preserves every actual transition,
assuming the initial table covers the word. The only axioms reported
were propext, Classical.choice and Quot.sound.

Run `scripts/capped.sh python3 problems/a309782/links.py` after the
one-based repeat test. This measures the extra pruning separately from
the C++ traversal. The counts concern candidate supports missing 1 and 2
with at least six single digits, including 3 and 9.

| Size | Supports after repeat test | Tables tightened | Triples removed | Supports eliminated |
| --- | ---: | ---: | ---: | ---: |
| 12 | 245 | 145 | 2180 | 0 |
| 13 | 161 | 115 | 1825 | 0 |

The two-sided test still permits separate local choices that need not
agree on later returns to a request. It gives no improvement to the
density bound by itself.

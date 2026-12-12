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
| 12 at period 120 | 99 | 30 | 1,384,278,111 | 74 |

All rows above finished without a cutoff. Thus a cycle missing a digit must use at least twelve requests and have period at least 140. The period-140 extension reached the three-billion-node limit on three of the size-twelve sets, leaving this period open.

The grouped search separately rules out all sets with at most five one-digit requests. After the largest-digit test the size-four case used 40,447 nodes and the nine size-five cases used 386,442,775 nodes, with no cutoff. The node counts are reproducibility checks, not bounds on the period.

At six one-digit requests, `scripts/capped.sh .oma/orbits 6 3000000000 --low` excluded 22 of 27 surviving sets. The five unresolved masks were 380, 444, 476, 492 and 500, corresponding to missing digits 1, 2 and one of 8, 7, 6, 5, 4 respectively. A follow-up at 50 billion nodes per set reached the limit for 444, 476 and 492 before the run was stopped at the research checkpoint. Retain the five cases from the completed run. No conclusion follows from reaching a cutoff. The seven- and eight-digit cases also remain open. A possible next test is to propagate forced repetitions backward. For example, when 1 is absent every visit to 9 emitting 2 must be the third visit in the forced block 9,9,9,10,3. Each such visit has a unique previous visit emitting 1 and that previous visit must itself follow the visit emitting 0.

These are computer-assisted results outside Lean. The search does not certify the full R1.H1 obligation.

## Consequence for the actual greedy sequence

Discard a prefix after which all remaining requests occur infinitely often. By R1.H2, in this tail there are arbitrarily long windows with independent digit counters. Initialize each counter to the digit it first emits in the window, using any digit for unvisited requests. The recurrence then follows the finite map throughout the window apart from the last two transitions. Take a window longer than the number of states plus two. A repeated state yields a periodic orbit whose requests all occur infinitely often in the real sequence. We do not assume that the real sequence itself is periodic.

Each infinitely recurring request guarantees every integer with that prefix. Otherwise a permanently missing integer m matching that prefix would force infinitely many distinct choices below m. This is the fairness argument of R1.

Consequently at least six one-digit prefixes are covered in full. Moreover the **lower natural density of the range is at least 4/9**. To see this, write X = xB where B is a power of ten and 1 ≤ x < 10. Count covered integers below X in units of B, ignoring a bounded rounding error before division by B. If the orbit contains all nine digits, coverage is complete. Otherwise it uses at least twelve requests.

* If 1 is present, six full leading digits give at least 2/3 units below B. For 1 ≤ x ≤ 2 add x−1, and for 2 ≤ x ≤ 3 add at least 1. For 3 ≤ x ≤ 4 add at least 1+(x−3), since at least one of 2 and 3 is present. For 4 ≤ x ≤ 5 add at least 2. For x ≥ 5 add at least x−4, since at most three units can be missing. Each resulting bound is at least 4x/9.
* If 1 is absent, write r for the number of single-digit requests and h for the number of two-digit requests. Then 6 ≤ r ≤ 8, h ≥ 12−r and the prefixes are disjoint. They cover at least (r+h/10)/9 ≥ 11/15 units below B. For 1 ≤ x ≤ 2 add at least max(0,x−2+h/10), giving at least 4x/9 since h ≥ 4. For 2 ≤ x ≤ 3 the total is at least (r+h)/9 ≥ 4/3. Digit 3 is present, so for 3 ≤ x ≤ 4 add x−3 to this last bound and for 4 ≤ x ≤ 5 add 1. For x ≥ 5 the current decade misses at most 9−r−h/10 ≤ 12/5 units. Hence the total is at least 11/15 + x−1−12/5 ≥ 4x/9.

Here the contribution below B follows by summing the decimal blocks of all shorter lengths. Dividing by x and taking the lower limit proves the bound.

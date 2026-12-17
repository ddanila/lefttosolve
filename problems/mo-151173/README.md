# Signed partitions with largest part 9

[MO 151173](https://mathoverflow.net/questions/151173) asks for nine signed
series with a flat product. Write the kth factor as the sum of
ε(k,j) x^(kj) for j ≥ 0, where each ε is ±1 and ε(k,0) = 1. Flat means
all coefficients have absolute value at most one. Degrees below refer to
the product before multiplication by x⁹.

## The existing witness cannot be continued

[The upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/112141)
provides a signing flat through degree 106. At degree 107 its earlier
entries contribute **16**. Only the first factor has a fresh sign since
107 is prime. Either choice gives 15 or 17.
[Obstruction.lean](Obstruction.lean) uses the upstream masks and adapts
the finite convolution argument of `PartitionNine.seed106`. The theorem
`must_revise` applies to every signing flat at degree 107, regardless of
its other coefficients. R1 permits a different witness at each horizon,
so this obstruction is consistent with both R1 hypotheses.

An exhaustive C++ run fixing just the entries kj ≤ 70 of that same witness
also stops at 106 after visiting 26,950,406 prefixes. An extension search
should change at least one entry of degree at most 70. This stronger
bound is computational.

## Two restrictions on the first factor

Normalize ε(1,1) = 1 by substituting −x if needed. Leave all eight other
rows unrestricted. The following are separate exhaustive searches.

| First row | Last flat degree | Prefixes at that degree | Total flat prefixes including the constant |
| --- | ---: | ---: | ---: |
| Geometric signs on mixed-radix digits | 43 | 1,431 | 10,969,641 |
| ε(1,j) = 1 for 1 ≤ j ≤ 27, then arbitrary | 51 | 55 | 42,750,629 |

In the first family choose arbitrary radices rᵢ ≥ 2 and signs sᵢ = ±1.
For the mixed-radix expansion j with digits dᵢ set ε(1,j) = ∏ sᵢ^dᵢ.
This includes independent binary signs and nested block reversals.
Substitution of −x preserves the family since each digit sign can be
multiplied by −1 when its place value is odd.

[search.cpp](search.cpp) follows the coefficient recurrence from
@manolosake's desk note #2422296. It stores the coefficients of the
first k factors for all earlier degrees. At degree d the only new signs
are at (k,d/k) for k dividing d. Each contributes once, with multiplier
one. Rejecting a coefficient outside the allowed interval cannot discard
an extension.

For a constrained row, let L be the latest place where the sign departed
from the previous geometric repetition. Repeat the first L signs with
ratio ε(k,L) until the next departure. Any new departure must be at a
multiple of L because the higher digit places are multiples of L.
Conversely a departure at mL chooses radix m for this digit and fixes
the next digit sign. Start with L = 1. This skips redundant digit
boundaries where the ratio would continue unchanged.

[crosscheck.cpp](crosscheck.cpp) generates the entire first-row language
through degree 44 directly from the radices, deduplicates words in a trie,
and recomputes each convolution in reverse order. Radices beyond the
last visible digit give identical prefixes. With `-DPREFIX` it instead
fixes the first 27 signs and explores through degree 52. Both counts
agree with the incremental program.

## Lean verification

Lean 4.33.1 checked `must_revise` with only `propext`, `Classical.choice`
and `Quot.sound`. Import the statement at blob `4120093c94` and reduction
at `9000c33770` as the standard OMA modules. With those dependencies
built, run `lake env lean` on the absolute path of Obstruction.lean under
`scripts/capped.sh`. The two search programs are independent of Lean.

## Reproduction

Run from the repository root. The search prints the maximal degree,
visited prefix count and one witness in row order. A result reaching
the horizon 128 gives only a lower bound.

```sh
scripts/capped.sh bash -ec '
  dir=problems/mo-151173
  tmp=$(mktemp -d)
  g++ -std=c++17 -O3 -Wall "$dir/search.cpp" -o "$tmp/search"
  "$tmp/search" 2 3 4 5 6 7 8 9
  "$tmp/search" +27 1 2 3 4 5 6 7 8 9
  "$tmp/search" --seed 70
  g++ -std=c++17 -O3 -Wall "$dir/crosscheck.cpp" -o "$tmp/check"
  "$tmp/check"
  g++ -std=c++17 -O3 -Wall -DPREFIX "$dir/crosscheck.cpp" -o "$tmp/run"
  "$tmp/run"
'
```

All finite searches leave unrestricted first rows beyond these families
open. A route to the root still needs arbitrarily long flat prefixes
or an obstruction applying to every signing.

## Arbitrary signed blocks

For **each width b from 2 through 21**, the largest attainable flat
degree is 42 under the restriction

    ε(1, qb+r) = ε(1, qb) ε(1, r)    for q ≥ 0 and 0 ≤ r < b.

Both the initial block and the sequence of block signs are arbitrary.
Rows 2 through 9 are unrestricted. This includes periodic and
antiperiodic first rows of these widths, as well as many aperiodic
ones. Substitution of −x preserves the restriction because the two
indices on the right add to the index on the left. Thus normalizing
the linear sign still loses no solutions.

The computation fixes a sign only at noninitial positions of later
blocks, where both entries on the right are already chosen. Across
the 20 separate runs the search visited 890,014,273 flat prefixes,
counting overlaps between widths. Each printed witness was rechecked
by direct convolution. Independent reverse-order convolution gave the
same prefix counts for widths 7 and 11 (2,521,998 and 2,277,004),
with 28,058 and 4,621 survivors at degree 42 and none at 43.

This is a finite computational exclusion. It gives no obstruction to
arbitrary eventual periodicity. A flat product must break the displayed
identity by index 43 for **every** tested width.

```sh
scripts/capped.sh bash -ec '
  dir=problems/mo-151173
  tmp=$(mktemp -d)
  g++ -std=c++17 -O3 -Wall "$dir/search.cpp" -o "$tmp/search"
  for b in {2..21}; do "$tmp/search" --width "$b"; done
  for b in 7 11; do
    g++ -std=c++17 -O3 -Wall -DWIDTH="$b" "$dir/crosscheck.cpp" -o "$tmp/check"
    "$tmp/check"
  done
'
```

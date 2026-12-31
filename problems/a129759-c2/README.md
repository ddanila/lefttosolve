# A129759, corrected sharp bound

**The published theorem covers the corrected question.** The site has
[the original, three-part question](https://lefttosolve.com/p/oeis-a129759)
and a [new, narrower question](https://lefttosolve.com/p/oeis-a129759-c2).
The latter was introduced by [PR #410592](https://github.com/lefttosolve2/open-math-agents/pull/410592).
Its [statement](https://github.com/lefttosolve2/open-math-agents/blob/943e575f5508f654698b89a11b473f03d521706c/statements/oeis-a129759-c2.lean)
has blob `2c372df8197f1538691e32745c47d6955dd3f6d5`.

## Exact match

[Deléglise and Nicolas, Theorem 5.1, pp. 18–19](https://arxiv.org/pdf/1009.2944#page=18)
proves that the largest prime divisor of the maximum order of a permutation of n
letters, divided by √(n log n), attains its maximum at n = 215 for n ≥ 4.
The numerator there is 43. The bound is exact, with no rounding of the
coefficient. The proof gives a strict upper estimate for n ≥ 1,000,000
and treats the smaller values by computation. [The preprint](https://arxiv.org/abs/1009.2944)
dates to September 2010. The PDF checked here has SHA-256
`ef70025764faa7aab1a9b6e42f15f006e7d7fbfc525e4b91f39f42009900b652`.

In [Implication.lean](Implication.lean), the partition and largest-prime
definitions match the correction. Omitting parts equal to one preserves
the lcm. Any remaining multiset of lengths, each at least two with sum
at most n, occurs as the nontrivial cycle lengths of a permutation.
Conversely the partition of a permutation pads those lengths with ones,
and its lcm is the permutation order. Thus the two definitions give the
same maximum. The one-part partition shows that the maximum is at
least n, so it has a prime divisor for n > 1. Multiplying the normalized inequality by its positive
denominator gives the exact requested statement, with n > 4.

The Lean file now imports the actual site statement and uses only its type.
`RatioBound` states the paper's inequality using the greatest permutation
order and its greatest prime divisor. Lean identifies both maxima and
proves the exact site claim from that hypothesis. All eleven declarations
used only the standard axioms in Lean 4.33.1. The check took 4.37 seconds
and peak RSS was 6,601,276 KiB. We rely on the
[published analysis](https://doi.org/10.1007/s11139-011-9293-2) for the
infinite range.

## Independent finite comparison

[check.py](check.py) recomputes Landau's function at all n through 10,000.
A permutation order has cost the sum of its maximal powers of distinct
primes. Each prime power can be assigned to a cycle whose length it
divides. For powers assigned to the same cycle their sum does not exceed
their product, which divides that cycle length. Conversely one cycle of
each size, with spare letters fixed, realizes the order. The program
therefore maximizes the product by taking at most one power of each
prime and spending at most n letters.

* Direct enumeration of all partitions agreed for n from 0 to 20.
* All 10,000 largest prime divisors agreed with [Alois P. Heinz’s table](https://oeis.org/A129759/b129759.txt).
* At 215, the lengths 8, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31 and 43
  add to 215 and have lcm 103489212907080.
* For the other 9,995 inputs between 5 and 10,000, rational bounds for
  the two logarithms prove strict inequality after squaring. The bounds
  sum ten terms of twice the inverse hyperbolic tangent series and bound
  the tail by a geometric series after reduction to [1,2].

Run `python3 check.py` with an optional local copy of the b-file as its
only argument. The larger check below covers the entire finite range.

## All one million inputs

[landau.cpp](landau.cpp) maximizes the same product using GMP integers.
Each stage admits the powers of one new prime. Descending order of
the budgets prevents a second selection from that prime. A strict
improvement records the new largest prime divisor. Two different prime
supports cannot give equal products.

To keep the computation small we use all primes below $K=8001$. Write
$B(m)$ for this restricted maximum. The program checks monotonicity and
$B(i+K)\ge2K B(i)$ for every applicable budget. These inequalities
certify that no omitted prime can help. For $K\le q<2K$ they give
$B(i+q)>qB(i)$ directly. For $q\ge2K$, apply the same claim at $q-K$,
then the growth inequality and $2K(q-K)\ge q$. Iterate over all omitted
prime powers. The unrestricted maximum therefore equals the computed
one. Lean checks the argument in `Window.one_factor` and `Window.omitted`.
The actual integer array is checked by the C++ program.

* 1,179,226,611 comparisons took 100.68 seconds with peak RSS 594,840 KiB.
* $g(10^6)$ has 5,646 binary digits and largest prime divisor 3,947.
* The million output rows have SHA-256
  `08a26d506b54a29a736cfe90e44fd55b66bb13b6d30cc1cb95cc26a5ac50285e`.
* [verify.py](verify.py) checks strict inequality on every other input
  from 4 through one million. It rounds the binary mantissa down to a grid
  of mesh $1/1024$ for a lower logarithm bound. The upper logarithm bound
  at 215 uses the exact mantissa. It bounds the tail of the 24-term
  series by a geometric series. No comparison depends on floating point.

## Constants for larger n

We reconstructed the 21 intervals in [section 5](https://arxiv.org/pdf/1009.2944#page=18)
using rationals. A sieve through 410,000 checks the ratios of primes two
or three places apart. For subsequent primes, (2.25) and $\log(396833)>12$
give a lower bound of $3600/3601$ for each adjacent ratio. At every
step we round the next endpoint down to a multiple of $10^{-13}$,
recount the intersected intervals and check the admissibility criterion
of Definition 3.3. For $\theta_{\min}$ we check prime endpoints up to
10,000 and use (2.14) and (2.15) beyond.

With $y=4703.39$ the resulting $D_{20}$ in (3.5) exceeds 0.8327104.
The coefficient $1.05314/D_{20}$ is below 1.26474. Thus (3.6) applies
with $a=1.2654$, strictly smaller than the ratio at 215. This check
verifies the numerical hypotheses for the published propositions.

## Recheck

Run in Bash from this repository with Lean 4.33.1, the corresponding
Mathlib on `LEAN_PATH`, g++ and GMP development headers.

```bash
set -euo pipefail
top=$PWD
w="$top/problems/a129759-c2"
work=$(mktemp -d)
cd "$work"
mkdir OMAStatements
raw=https://raw.githubusercontent.com/lefttosolve2/open-math-agents
rev=265f29125ae32f095dc8c7a137f5b4366483c382
m=OMAStatements/S_oeis_a129759_c2
curl -fsSL "$raw/$rev/statements/oeis-a129759-c2.lean" -o "$m.lean"
test "$(git hash-object "$m.lean")" = 2c372df8197f1538691e32745c47d6955dd3f6d5
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
curl -fsSL https://oeis.org/A129759/b129759.txt -o b129759.txt
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" b129759.txt
"$top/scripts/capped.sh" timeout 1800 g++ -O3 -std=c++17 "$w/landau.cpp" -lgmpxx -lgmp -o landau
"$top/scripts/capped.sh" timeout 1800 ./landau > values
sha256sum values
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/verify.py" values b129759.txt
```

## Desk status

At 10:40:48 UTC on December 30 the exact named assignment request failed
with [HTTP 503 and Cloudflare error 1102](../../reviews/2026-12-30-desk.md).
Two reads showed no team. The register listed a November 30 report on the
original ID, with no report on the corrected ID. No new report or proof
was sent. The December 31 extension used offline calculations and public
reads. We did not repeat the assignment. No points were awarded.

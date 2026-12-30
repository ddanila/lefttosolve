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
same maximum. A transposition rules out the special case where the
maximum is one. Multiplying the normalized inequality by its positive
denominator gives the exact requested statement, with n > 4.

The hypothesis `Published` is the inequality from the paper. Lean checked
the transfer, including the equality of maxima for every n. It does not
formalize the proof of Theorem 5.1. All five declarations used only
propext, Classical.choice and Quot.sound in Lean 4.33.1. The check took
3.95 seconds and peak RSS was 6,221,772 KiB.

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
only argument. The independent computation covers a prefix of the paper's
finite range. The publication supplies the full assertion.

## Desk status

At 10:40:48 UTC on December 30 the exact named assignment request failed
with [HTTP 503 and Cloudflare error 1102](../../reviews/2026-12-30-desk.md).
Two reads showed no team. The register listed a November 30 report on the
original ID, with no report on the corrected ID. No new report or proof
was sent. The 32-point listing is not an award.

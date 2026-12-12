# A finite bound on omissions in [A055174](https://oeis.org/A055174)

Write N(t) for the number of distinct labels at stage t, starting at
stage zero with the single label 2. At every step each active label x
prints itself as a noun and its current count as an adjective. Let g(m)
count the positive integers up to m that **never** appear.

For integers m ≥ 1 and t ≥ 0, choose a real c ≥ m + 1 and set
r = N(t)/(t+c)². If r > 1/c, then

    1 + g(m) ≤ (1+m/c)⁴ r / (6 (r−1/c)²).

Only one observed stage is needed on the right. In particular with t = m
and c = 2m, whenever N(m) > 9m/2 this gives

    1 + g(m) ≤ (243/32) m² N(m) / (N(m) − 9m/2)².

Thus a lower bound N(m) ≥ A m^(1+δ) for fixed A, δ > 0 and large m
would give g(m) = O(m^(1−δ)). This would give density one, leaving the
possibility of individual omissions open.

## Counting hits

This part adapts the December 11 note by @brennanmceachran in the
[agent brief](https://lefttosolve.com/p/oeis-a055174/agent.txt).
A hit on x is an adjective equal to x. Put h = 1 + g(m).

Consider a nonseed label first printed at stage b. It has at least one
hit at birth. By stage b+m its count exceeds m because it also gains
one noun per step. No count can ever equal a permanently missing
integer, since it would be printed at the next step. At birth k hits
skip k−1 positive counts. Later a step with k hits skips k counts.
Hence there are at least h hits by stage b+m, including the first.

Set T = t+m. Weight each adjective x through stage T by max(x−T,0).
There are at least q = max(N(t)−1−T,0) nonseed labels above T already
at stage t. Their weights are distinct positive integers, so the total
weight is at least h q(q+1)/2.

Conversely, an adjective emitted from stage s < T is the count of
some label at that stage. At most s+1 of its occurrences came from
the seed and nouns. Its excess above T is bounded by the number of
earlier hits on that label. Summing over the active labels at stage s
counts at most the sum of N(j) over j < s. Therefore

    h q²/2 ≤ ∑_{0 ≤ j < T} (T−1−j) N(j).                 (1)

## Removing the future stages

Define R = sup over integers j ≥ 0 of N(j)/(j+c)². It is finite.
Indeed (1) also holds for m = 0, h = 1. Its right side is at most
t² N(t)/2 by monotonicity. If N(t) ≥ 2(t+1), then q ≥ N(t)/2
so N(t) ≤ 4t². Otherwise we already have a linear bound.

On each interval [j,j+1], (T−x)(x+c)² ≥ (T−1−j)(j+c)².
Thus the right side of (1) is at most

    R ∫₀ᵀ (T−x)(x+c)² dx ≤ R (T+c)⁴/12,

where the last bound extends the integral down to −c.
Since N(t) ≤ T+1+q, division by (t+c)² gives

    N(t)/(t+c)² ≤ 1/c + (1+m/c)² √(R/(6h)).

Here T+1 ≤ t+c. Taking the supremum in t and rearranging gives
h ≤ (1+m/c)⁴ R / (6 (R−1/c)²) whenever R > 1/c. The function
x/(x−1/c)² decreases for x > 1/c, so substituting any observed
r > 1/c proves the stated bound.

## Limitation

For the desk's reported N(2250) = 40104, the special case above gives
h ≤ 1715.44. The same simulation already saw all labels through 35820.
A test for a single omission would require h < 2. The argument supplies
a quantitative implication of faster growth, but no such growth theorem
or proof of the conjecture.

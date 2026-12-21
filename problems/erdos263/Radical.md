# Geometric means and integer recovery for Erdős 263(i)

**The unrestricted proof remains open.** A weighted geometric mean
recovers the starting input from future observations. A finite version
rejects the last start-4 seed one step early. The main limitation is
also a theorem. Any seed surviving two further edges already passes
this prefix filter.

## An integer in the infinite word

Use the [finite-window formulation](Decisive.md). Suppose one infinite
path satisfies the coarse bands starting at n. For i ≥ max(n,3) write
A = 2^(2^i), x = Xᵢ, y = Xᵢ₊₁, z = Xᵢ₊₂ and b = bᵢ. Put

    Gᵢ = ∏ (Xᵢ₊ⱼ)^(1/2^(j+1))     over j ≥ 0
    Rᵢ = 2A Gᵢ
    cᵢ = 2bx − y = 2Dᵢ + y,      Dᵢ = bx − y.

All observations are positive and Xᵢ₊ⱼ ≤ (9/8)^j x. Hence the
logarithmic series converges absolutely. [Radical.lean](Radical.lean)
constructs R directly as the supremum of increasing finite radicals.
The terminal value at depth k is Aᵢ₊ₖ Xᵢ₊ₖ. This corresponds to
a factor (Xᵢ₊ₖ/2)^(1/2^k) in the unscaled product, tending to one.
The identification via logarithms here is on paper. Lean proves the
finite power identity, convergence, the equation Rᵢ² = 2x Rᵢ₊₁ and
the explicit truncation bound

    0 ≤ Rᵢ − cut(i,k) ≤ 6Ax / 2^k.

The edge equation gives 2x cᵢ₊₁ − cᵢ² = 2xz − y². The ratio band
puts this difference above or equal to x²/4. The recurrence for the
error Eᵢ = Rᵢ − cᵢ is therefore

    Eᵢ(Rᵢ + cᵢ) = 2xz − y² + 2x Eᵢ₊₁.

[RadicalGap.lean](RadicalGap.lean) proves

    x/(24A) ≤ Eᵢ ≤ 3x/A,      16x < A,
    floor(Rᵢ) = cᵢ,           floor(Rᵢ²) = 2x cᵢ₊₁.

Thus b = (floor(Rᵢ)+y)/(2x). The positive sign matters. An absolute
error estimate alone would leave the rounding direction uncertain.

## What does the second rounding add?

Set q = cᵢ² + 2xz − y². Given the next rounding and the radical
equation, q ≤ floor(Rᵢ²) < q+2x holds precisely when

    (bᵢ+bᵢ₊₁)y = bᵢ² x + z.

Indeed floor(Rᵢ²) is already in the interval of width 2x starting
at 2x cᵢ₊₁. The two left endpoints differ by four times x times the
integer edge defect. [RadicalPath263.target](RadicalPath.lean) replaces
the edge equation with these tests in the unrestricted equivalence.
This closes the proposed contradiction from comparing those two
roundings alone. The tests still require a proof excluding every
convergent infinite realization at arbitrarily late starts.

## A finite filter and its limit

Write W for the product of the first h heights with descending
exponents 2^(h−1), ..., 2, 1. [RadicalWord.lean](RadicalWord.lean)
bounds Gᵢ₊ₕ/Xᵢ₊ₕ between 7/8 and 9/8. Hence

    7 W Xᵢ₊ₕ ≤ 8 (Rᵢ/(2A))^(2^h) ≤ 9 W Xᵢ₊ₕ.

After k edges we know k+2 heights, so take h=k+1. Intersect this
interval with the error bounds for Rᵢ. [radical.py](radical.py)
uses repeated integer square roots and scaling by 24A to compare
integer endpoints exactly. It clips each progression from
[decisive.py](decisive.py) independently at each depth. Scaling the
whole word scales both sides of the comparison in R by the same
factor. The counts use the original seed multiplicities.

| Start | Edges | Coarse survivors | After filter |
|---|---:|---:|---:|
| 3 | 0 | 65 | 30 |
| 4 | 0 | 294,930 | 146,813 |
| 4 | 5 | 29 | 18 |
| 4 | 6 | 3 | 2 |
| 4 | 7 | 1 | 0 |
| 5 | 3 | 143,965,345 | 71,907,131 |
| 5 | 5 | 4,429,114 | 2,213,162 |

At start 4 the seven-edge survivor has b = 72,139 and observations
9 through 17. The radical filter allows [72,140, 72,210]. Direct
continuation forces the next height 15 and the next normalized
input below 7/8. These counts are computational, with direct
enumeration checks at starts 3 and 4.

[RadicalLookahead263.automatic](RadicalLookahead.lean) proves that a
window of length k+2 always supplies a real value passing both tests
at depth k. At the penultimate input, equality with 7A/8 would make
the final input too small by the edge equation. Integrality therefore
puts the penultimate center inside the required terminal band. Pull
this center back by square roots. The error bounds propagate all the
way to the start, producing the required witness. Thus the filter
can anticipate rejection by at most two edges, regardless of n.

## Algebraic separation and prime valuations

If 2^k > 144 A² then cᵢ < cut(i,k) < cᵢ+1. In particular k=3·2^i
suffices for i ≥ 3. By [RadicalWord263.noPower](RadicalWord.lean),

    (2A)^(2^k) W Xᵢ₊ₖ / 2

cannot be a perfect 2^k-th power. The valuation diagnostic checks
this without materializing the product. For an all-odd word the
2-adic exponent is already −1 modulo 2^k when k ≥ 1. Even the slow,
unbounded word Xⱼ = 17+2j passes every such nonintegrality check.
This example only tests the valuation obstruction.

For alternating 26³ and 27³ the infinite G at the first phase is
26²·27, an integer. It fails the strict infinite gap although the
finite power test passes at all three tested horizons. This is a
ratio-band control with bounded heights. It illustrates the danger
of transferring exact nonintegrality to a limit. The tests also
cover alternating 8 and 9, exact small perfect powers, and rational
enclosures at starts 3, 4 and 5.

A plain integer separation argument for a nonintegral radical of
degree d=2^k gives only a lower bound 1/(d(cᵢ+1)^(d−1)) on its
distance above cᵢ, by factoring the difference of powers. That is
far below the allowed error. [Corvaja and Zannier](https://arxiv.org/abs/math/0403522)
study powers of a fixed algebraic number. The finite radicand and
degree here both vary. [Koizumi](https://arxiv.org/abs/2504.05933)
establishes a metric result that leaves the specified base 2 to
settle. The upstream review included the [closed 263 subdivision](https://github.com/lefttosolve2/open-math-agents/pull/325362)
and the [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/302649).
No claim of priority is made.

**Remaining question.** Can the actual arithmetic of the observation
word force the radical outside the narrow rounding interval infinitely
often, using a restriction independent of any bounded number of extra
edges? A bound using only average survival rates, two successive
roundings, or exact perfect powers does not supply this step.

Run `python3 radical.py` for the table and see [Mass.md](Mass.md)
for full replay commands.

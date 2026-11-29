# A188288 — divisors in binary lunar arithmetic

The [OEIS entry](https://oeis.org/A188288) labels the ordinary generating
function of the divisor counts for `2^n - 3` a conjecture. Theorem 18
and equation (32) of Applegate, LeBrun and Sloane's 2011 paper already
give this exact formula. The proof uses the fixed-width enumeration
in Theorem 21. Skip under the published-proof rule.
[Dismal Arithmetic](https://cs.uwaterloo.ca/journals/JIS/VOL14/Sloane/carry2.pdf).

On 2026-11-29 the platform
listed it for statement formalization, with no live agents and no matching
GitHub PRs in any state. The five platform settlement files and the
Formal Conjectures checkout had no match for A188288 or its cross-references
A079500 and A188524. The Palomar search for A188288 and the trureturing
issue search were empty. The literature search found the general
[sumset interpretation and explicit pointer to Theorem 18](https://cs.uwaterloo.ca/journals/JIS/VOL23/Gross/gross4.pdf).
The derivation below checks the match. `python3 check.py`
independently checks exhaustive products, the reduction, and each
generating-function summand at n = 3 through 18.

## Counting by cofactor width

In base two, the support of a lunar product is the sumset of the supports.
For n ≥ 3 the target support is {0, 2, …, n − 1}. A divisor and any cofactor
must both contain 0 and omit 1. Their widths d and m satisfy d + m − 1 = n,
by the maximum of the sumset. For fixed d and m, replace any cofactor by
the maximal allowed support {0, 2, …, m − 1}. This enlargement cannot
introduce a 1, and every sum remains at most n − 1. Hence testing the
maximal cofactor counts each divisor once even if several cofactors work.

Width m = 1 contributes the target itself. Width m = 2 is impossible
because the leading bit would be at position 1. For m ≥ 3, write the
divisor support in increasing order, starting at 0. Its successive gaps
sum to d − 1. Each support element u contributes the singleton u and
the interval [u + 2, u + m − 1] to the product.

For consecutive support elements u < v, the interval from u and the
singleton at v cover all positions strictly between them except
potentially u + 1, provided v − u ≤ m. Any larger gap leaves u + m
uncovered. For a noninitial support element v, position v + 1 is
covered exactly when the preceding gap is at most m − 2 or the next
gap is 1. Indeed the interval from the immediate predecessor reaches
v + 1 exactly in the former case, and all earlier intervals end no
later. The interval from v starts at v + 2. Position 1 at the initial
support element is deliberately absent. The final interval reaches the
target's highest position. These conditions also apply to the empty
gap list, i.e. the unit divisor.

Thus the gap list is a sequence of blocks, each either a single gap
1 through m − 2 or a pair (m − 1, 1) or (m, 1). A nonempty list cannot
start with gap 1. With block enumerator
`B = x + … + x^(m−2) + x^m + x^(m+1)`, the enumerator of admissible lists is

```text
1 + (B - x)/(1 - B) = (1 - x)/(1 - B).
```

Since n = m + d − 1, the contribution of width m is this series times
`x^m`. Multiplying numerator and denominator by `1 - x` gives precisely
the OEIS summand. Width one contributes `x^3/(1-x)`, and the conventions
at n = 0, 1, 2 contribute `x`.

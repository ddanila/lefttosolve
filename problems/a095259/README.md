# Adjacent divisors in A095258

[A095259](https://oeis.org/A095259) asks whether its first-occurrence
function inverts [A095258](https://oeis.org/A095258) on all positive
integers. [Overlap.lean](Overlap.lean) gives an unconditional overlap
theorem and a necessary growth condition for any counterexample.

Let dᵢ be term i+1, counting from i = 0. Put Tᵢ = 2 + the sum of all earlier terms.
The rule picks the least unused positive divisor of Tᵢ.
Adjacent terms x = dᵢ and y = dᵢ₊₁ both divide Tᵢ₊₁, so

    xy ≤ gcd(x,y) Tᵢ₊₁.

## Infinitely many adjacent pairs have gcd greater than two

This is `unbounded_indices`. The indices are unbounded. The theorem
does not assert that the gcd itself is unbounded.

Suppose all sufficiently late pairs have gcd at most two. If y is odd
the growth ratio Tᵢ₊₁/Tᵢ is at most y/(y−1), and if y is even it
is at most y/(y−2). Discard the finitely many indices with y ≤ 4.
For each remaining even y the extra factor satisfies

    ((y−1)/(y−2))² ≤ (y−2)/(y−4).

For any n distinct positive integers j, the product of (j+1)/j is
at most n+1 by comparison with the first n such factors. Use this
first with j = y−1 and then with j = y/2−2 for the even terms.
Thus Tₖ₊ₙ² ≤ Tₖ²(n+1)³. Distinctness gives Tₖ₊ₙ ≥ n(n+1)/2.
The theorem `window` makes the contradiction explicit within
4Tₖ²+2 steps of any k past the cutoff.

## A missing value forces logarithmic growth from exceptional pairs

Set w(y) to 3 on multiples of three, 2 on other even numbers and
1 elsewhere. Count a step as exceptional if xy > w(y) Tᵢ₊₁.
Such a step necessarily has gcd(x,y) > 3. Let E(k,n) be the sum of
x/Tᵢ over the exceptional steps k ≤ i < k+n.

If m > 0 never occurs and k is late enough that all y ≥ 24, then
`log_pressure` proves for every n > 0 that

    log(n+1) ≤ 4m log(2⁶ Tₖ⁶ 3¹²) + 24m E(k,n).

Consequently, a subsequence with E(k,n)/log(n+1) tending to zero
for every fixed k would suffice for the full inverse identity.
The theorems `inverse_of_sublog`, `inverse_of_bounded_mass` and
`inverse_of_small_gcd` give increasingly restrictive sufficient
conditions. None has been established for the sequence.

To prove the bound, use z = ⌊y/6⌋−3. On ordinary steps, Bernoulli's
inequality and 6(z+w(y)) ≤ y give

    (Tᵢ₊₁/Tᵢ)⁶ ≤ ((z+1)/z)^w(y).

On exceptional steps an extra multiplier exp(6x/Tᵢ) suffices.
Within each residue class modulo six the z values are distinct.
The six weights sum to 12, hence the product for any N distinct
values is at most (N+1)¹².

Every divisor of a term must also occur by the greedy rule.
Thus when m is missing, we can add n unused multiples 24mj for
1 ≤ j ≤ n. The product for these extra values raised to 4m
is at least n+1, again by Bernoulli and telescoping. Apply the
product bound with N = 2n and use Tₖ₊ₙ ≥ n²/2 to obtain the result.

## Checks and limitations

Run `scripts/capped.sh python3 problems/a095259/sample.py` from the
repository root with GNU factor and stdbuf. The script checks the first
25 terms against OEIS. Counts and totals use integers. The sums of
relative growth use floating point. A nested pair means x divides y.

| Terms | Least missing | gcd > 3 | xy > 3Tᵢ₊₁ | Exceptional | E from start | Nested exceptional | Their contribution |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 41 | 49 | 26 | 28 | 5.4450 | 9 | 1.6090 |
| 1,000 | 367 | 627 | 173 | 179 | 19.3629 | 60 | 3.2442 |
| 10,000 | 1,291 | 6,725 | 883 | 889 | 55.4575 | 306 | 5.4545 |
| 20,000 | 3,041 | 13,782 | 1,608 | 1,614 | 73.3742 | 510 | 6.8620 |

The sample gives little support for the sufficient conditions. Most
exceptional growth comes from pairs with neither term dividing the
other. A new approach should study how those pairs introduce factors
into the next shifted total.

Lean 4.33.1 checked the five printed theorems with only propext,
Classical.choice and Quot.sound. Build the statement blob `c5ee01677a`
and [R1](https://github.com/lefttosolve2/open-math-agents/pull/138782)
blob `9e577e31df` as OMAStatements.S_oeis_a095259 and
OMAReductions.R_oeis_a095259_R1. Run lake env lean on the absolute
path to Overlap.lean under scripts/capped.sh. The greedy lemma is
from R1. The growth argument builds on @wzwzwz9394's desk note about
alternating parity and paired growth.

## Separating two sources of exceptional growth

The [reduction](../../reductions/oeis-a095259.R1.H2.R1.lean) submitted
under [receipt 95150](https://lefttosolve.com/r/95150) splits exceptional
growth according to whether the earlier term divides its successor.
Write A and B for the sums of relative growth over the nested and
non-nested exceptional steps of a block of length n starting at k.

If a positive m never occurs, no multiple of m occurs, by the parent
divisor lemma. The growth estimate proved in the file gives

    24m(A + B) ≥ log(n+1) − 4m log(2⁶ Tₖ⁶ 3¹²)

once all successors are at least 24. H1 asks that 48mA − log(n+1)
be bounded above under this avoidance assumption. H2 asks that
48mB − log(n+1) be unbounded below under the same assumption.
Adding the two would contradict the estimate. Both conditions remain
open. Their restriction to sequences avoiding all multiples of m
matters when interpreting the numerical sample.

## Three tests on a common multiplier

Write x = ga and y = gb for adjacent terms, where g is their gcd.
Both divide the middle total, so it equals gabc for a positive integer c.
The three successive totals are then

    Tᵢ = x(bc − 1),    Tᵢ₊₁ = gabc,    Tᵢ₊₂ = y(ac + 1).

If m is missing, a total divisible by m forces the greedy choice to
be strictly smaller than m. Eventually all choices are at least m
by injectivity. Thus m divides none of bc − 1, c and ac + 1 on this
tail. This applies also when neither term divides the other.

The growth bound forces arbitrarily late exceptional pairs, since
otherwise the exceptional sum on a late tail would vanish. Cancelling
gab in the exceptional inequality gives w(y)c < g. For example,
when g ≤ 2w(y), the only possible multiplier on an exceptional pair
is 1, so b ≡ 1 or a ≡ −1 modulo m would rule out that pair on the tail.

Lean checked `cofactor_test` and `exceptional_cofactors` in
[Overlap.lean](Overlap.lean) with only the same three standard axioms.
The remaining issue is to bound the growth from surviving multipliers.

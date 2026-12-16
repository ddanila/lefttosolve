# A300356

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/38210) asks for at least one representation for every n > 1, and for all n with exactly one representation to belong to the stated list and families. [OEIS A300356](https://oeis.org/A300356)

If m is even, multiplication by 4 of all four coordinates is a bijection from the representations for m to those for 4m. In a representation for 4m, the sum of the squares is 0 modulo 8. An odd square contributes 1, while an even square contributes 0 or 4. With at most four squares, a total of 0 modulo 8 forces every coordinate to be even. Dividing by 2 gives a representation of (2m)², again 0 modulo 8 since m is even. The coordinates are therefore multiples of 4. Dividing them by 4 preserves the order restrictions and reduces the exponent in x+63y by two. This exponent was odd and at least three, since x+63y is positive and divisible by 4. The reverse map scales the exponent up by two. Consequently the count for a multiple of eight reduces to that for its quotient by four.

An exact check for 2 ≤ n ≤ 1,000 found a representation for every n, and every count of one belonged to a listed family or exception. For each odd-exponent power P ≤ 64n, enumerate y from max(0, ceil((P−n)/63)) through floor(P/64), and set x = P−63y. For nonnegative R = n²−x²−y², enumerate z from 0 through floor(sqrt(R/2)), and count when R−z² is an exact square. These bounds enforce x ≥ y and z ≤ w while enumerating every possible quadruple exactly once.

## Verified converse

The [reduction](../../reductions/oeis-a300356.R1.lean) and [finite proof](../../proofs/oeis-a300356.R1.H1.lean) passed the upstream checker locally. Together they prove that every number on Sun’s list has exactly one representation. The registered statement asks for the opposite implication and positivity. The scaling argument and the twelve tests after scaling also appear in @vavo’s desk note #1953271.

The proof enumerates the 19 possible first-coordinate pairs for inputs through 316, then checks the third coordinate and recovers the fourth by integer square root. It certifies exactly one representation at 23 inputs.

- The twelve isolated odd inputs have two distinct witnesses after multiplication by four.
- Starting from 2 and 4 gives every positive power of two by repeated scaling.
- Starting from twice each of 3, 5, 7, 11, 15, 19 and 23 gives the seven families with odd exponent of two.
- The counts at 79 and 316 are checked separately because the exact scaling theorem requires an even input. Starting from 316 then covers every remaining member of that family.

Scaling always injects the smaller representation set into the larger one. Consequently H2 only needs two representations at each unlisted n greater than one with 4 not dividing n. This unbounded assertion remains open.

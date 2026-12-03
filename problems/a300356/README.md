# A300356

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/38210) asks for at least one representation for every n > 1, and for all n with exactly one representation to belong to the stated list and families. [OEIS A300356](https://oeis.org/A300356)

If m is even, multiplication by 4 of all four coordinates is a bijection from the representations for m to those for 4m. In a representation for 4m, the sum of the squares is 0 modulo 8. An odd square contributes 1, while an even square contributes 0 or 4. With at most four squares, a total of 0 modulo 8 forces every coordinate to be even. Dividing by 2 gives a representation of (2m)², again 0 modulo 8 since m is even. The coordinates are therefore multiples of 4. Dividing them by 4 preserves the order restrictions and reduces the exponent in x+63y by two. This exponent was odd and at least three, since x+63y is positive and divisible by 4. The reverse map scales the exponent up by two. Consequently the count for a multiple of eight reduces to that for its quotient by four.

An exact check for 2 ≤ n ≤ 1,000 found a representation for every n, and every count of one belonged to a listed family or exception. For each odd-exponent power P ≤ 64n, enumerate y from max(0, ceil((P−n)/63)) through floor(P/64), and set x = P−63y. For nonnegative R = n²−x²−y², enumerate z from 0 through floor(sqrt(R/2)), and count when R−z² is an exact square. These bounds enforce x ≥ y and z ≤ w while enumerating every possible quadruple exactly once.

The bijection leaves the unbounded cases with n odd or with 2-adic valuation one or two. Neither a uniform existence proof nor a uniform exclusion of unlisted unique counts was found for those cases.

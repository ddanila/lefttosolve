# A214882 inverse residues

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/75261)
asks for equidistribution modulo each odd integer of the sequence
`a(n) = (5^(2^n) mod 10^n)/5^n`. The least nonnegative representative
`a(n)` is exactly the inverse of `5^n` modulo `2^n`: before division,
the residue is divisible by `5^n` and is 1 modulo `2^n`.
The latter congruence follows by repeated squaring, since each
squaring increases the valuation of the difference from 1 by at
least one. The quotient lies in `[0,2^n)`.

For a fixed `r ≥ 2` and `n ≥ r`, the residues modulo `2^r`
cycle through precisely the classes congruent to 1 modulo 4,
with period `2^(r-2)`. Indeed, for positive `j`,
`v₂(5^j-1)=2+v₂(j)`: an odd power preserves the valuation, and
each doubling adds one because the other factor is 2 modulo 4.
The order of 5 therefore equals the number of these classes.
This gives their exact limiting frequencies. Modulo 2 all terms
are odd. The merged theorem concerns the odd-modulus case.

For an exact scan through 20,000, the inverse sequence was maintained
modulo the single fixed modulus `M=2^20000`. To divide a residue
`x` by 5 modulo `M`, add the unique multiple `j*M` with
`0 ≤ j < 5` that makes it divisible by 5, then divide. Reducing
the result modulo `2^n` gives the required term. The first 100
terms were cross-checked against the original power expression.
Counts modulo 3 were 6,724, 6,601 and 6,675, and modulo 5 they
were 4,049, 4,003, 3,994, 4,099 and 3,855.

The [closed reduction PR #163635](https://github.com/lefttosolve2/open-math-agents/pull/163635)
also proposed using the inverse formula and Weyl sums. The inverse
formula and the power-of-two periods do not give cancellation for
the sums at odd moduli. [OEIS entry](https://oeis.org/A214882)

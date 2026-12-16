# A282561

[Sun's conjecture](https://oeis.org/A282561) concerns representations
of n as x² + y² + z² + w² with 2x − y and 4z² + 724zw + w² square.
The first expression uses integer subtraction.

The [reduction](../../reductions/oeis-a282561.R2.lean) proves that
a(16n) = a(n), as observed by @AllInStride on the desk in #1032195.
Reduction modulo eight forces all four coordinates to be even. The
first square is then even and hence divisible by four. Thus y is
divisible by four. After halving, the number of odd coordinates must
be zero or four, and the second coordinate is even. This permits a
second halving. The square tests scale by four and sixteen, respectively.

The [certificate](../../proofs/oeis-a282561.R2.H1.lean) proves exact
uniqueness for zero and the nine positive bases, then applies the
scaling identity to every power of sixteen. Each coordinate is below
51 at the bases. Lean verifies coverage by 234 possible first pairs,
ranges over the third coordinate and recovers the fourth by square
root. An independent enumeration matched the [published counts](https://oeis.org/A282561/b282561.txt)
through 2559.

For t positive, the last two coordinates (t,0) and (0,t) give distinct
representations whenever 2x − y is square and n = x² + y² + t².
The remaining H2 asks for two representations at inputs outside the
base list that are indivisible by sixteen and admit no such axis pair.
This includes the unresolved general existence problem on those inputs.

# A282013

[Sun's conjecture](https://oeis.org/A282013) asks for at least one
representation for every n, with a second required outside eleven
families and zero. The [reduction](../../reductions/oeis-a282013.R2.lean)
proves that multiplying n by 16 preserves the exact count. Divisibility
by eight forces all four coordinates even. Since x is a square, x/2 is
still even, so the sum of squares modulo four after halving forces all
four coordinates even again. Both square conditions survive division by
four, including when the linear form is interpreted over the integers.

For n indivisible by 16, put d = y−z and s = y+z. Fix a square x and
an integer d for which 49x+48d is a square. The remaining equation is

    s² + 2w² = 2n − 2x² − d²,   s ≥ |d|.

The equation forces s and d to have the same parity. Hence (s+d)/2
and (s−d)/2 reconstruct nonnegative y and z. Distinct tuples (x,d,s,w)
give distinct original representations. Above 1039 we still need two
such tuples for every n indivisible by 16.

The [finite certificate](../../proofs/oeis-a282013.R2.H1.lean) encodes
each tuple as x + 64y + 4096z + 262144w. Lean checks the signed linear
form itself against the square of a candidate root. This prevents a
negative value truncated to zero from passing the test. The 975 inputs
indivisible by 16 through 1039 require two distinct witnesses except
at the eleven listed values, where one suffices.

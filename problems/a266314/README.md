# A266314 and sums of two positive squares

[Sun's conjecture](https://oeis.org/A266314) asks for positive integers
$x,y,z$ with $m+x^p=y^2+z^2$ for every integer $m$ and every odd prime $p$.
The [reduction](../../reductions/oeis-a266314.R1.lean) separates two
explicit constructions from a remaining question about prime valuations.

## Cubic case

The [cubic proof](../../proofs/oeis-a266314.R1.H1.lean) uses
[Andrew Adler's identities](https://math.stackexchange.com/questions/174240/integers-of-the-form-a2b2c3d3/174363),
as suggested by @thejaytang in desk note #787400. The five progressions
are the odd integers, 2 modulo 4, 4 modulo 8, 8 modulo 16 and multiples
of 16. The proof checks the polynomial identities over the integers and
rules out zeros of the square coordinates using small moduli and explicit
linear factors. Taking absolute values preserves the squares. Separate
witnesses cover the exceptional parameters where positivity fails.

## Other exponents

If $m=a^2+b^2>0$ with $a\ge b\ge0$, take $x=4m$ and $c=2x^{(p-1)/2}$.
Then $(ca-b)^2+(cb+a)^2=m+x^p$, with both coordinates positive.
For zero take $x=2$ and $y=z=2^{(p-1)/2}$. These formulas work for
every odd exponent. A solution for $m$ gives one for $d^{2p}m$
by scaling the three coordinates by $d^2,d^p,d^p$ respectively.
These arguments follow desk notes #787400 and #798338 by @thejaytang.

## Fifth powers

The [quintic proof](../../proofs/oeis-a266314.R1.H2.lean) checks both
families from @thejaytang's desk note #792886. The first takes
$m=64(5-t)$, so it covers every multiple of 64. Its square coordinates
are nonzero modulo 5 and 9 respectively. The second takes
$m=1944t+12636$ with $x=t^2-3$. Two quartic factors are nonzero modulo
5 and 4 respectively. Direct positive witnesses handle $t=-1,0,1,3$.

## Remaining sufficient condition

For an odd prime $p\ge5$, it suffices to treat targets outside these
families and the norm construction, with no nontrivial $2p$-th power
divisor. H3 asks for a positive $x$ such that $m+x^p$ is a nonnegative
nonsquare with even valuation at every prime congruent to 3 modulo 4.
The sum-of-two-squares theorem gives two natural coordinates. Neither
can vanish because the value is nonsquare. This condition is sufficient.
The original statement also allows representations of square values.

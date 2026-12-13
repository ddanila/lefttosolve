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

## Conditional proof for all targets

[Irreducible.lean](Irreducible.lean) proves `PowerTargets.conditional`
with the exact upstream conclusion and one explicit hypothesis
`PrimeValues`. This is a separate conditional route to the root.
It does not discharge H3.

The hypothesis says that an integer-valued rational polynomial,
irreducible over the rationals, with no fixed prime divisor takes values
of prime absolute value at arbitrarily large natural arguments.
This is the integer-valued form of [Bunyakovsky's conjecture](https://mathworld.wolfram.com/BouniakowskyConjecture.html).
The usual integer-coefficient version suffices by the following argument
outside Lean. Clear denominators by $D>0$. For each prime $q$ dividing
$D$, choose an argument where the original value is nonzero modulo $q$.
Use CRT to fix those arguments modulo $q^{1+v_q(D)}$ simultaneously.
On the resulting progression the coefficients are integral and no prime
dividing $D$ divides any value. Other primes see all residue classes.
The substitution preserves irreducibility. Change sign if needed.

### Non-power targets

Following desk note #798667 by @thejaytang, put $d=1$ for even $m$ and
$d=2$ for odd $m$. Let $x=d-m+8u$. Then $(m+x^p)/d$ is 1 modulo 4
since odd powers preserve odd residues modulo 8. For any odd prime, one
of $x=0,1$ modulo that prime avoids divisibility. The binomial is
irreducible for prime exponent since a rational $p$-th root of an
integer is integral, and $m$ is not a $p$-th power. A sufficiently late
prime value gives the result by Fermat's sum-of-two-squares theorem.

### Perfect powers

For $m=a^p$ with $a\ne0$, write $a=2^k b$ with $b$ odd. Taking
$t=2u+1$ and $x=2^k(2t^2-b)$ gives

$$
m+x^p=2^{kp+1}t^2 G(t),\qquad
G(t)=\frac{b^p+(2t^2-b)^p}{2t^2}.
$$

The geometric sum defines $G$ integrally, even at zero. Absorbing the
square $t^2$ leaves just one polynomial for the prime-value hypothesis.
[PowerTargets.lean](PowerTargets.lean) proves the following facts.

- For odd $t$, $G(t)$ is 1 modulo 4. For odd primes $q$, test $t=1$
  first. If $q$ divides $G(1)$ then $q$ divides neither $b$ nor $p$,
  so $G(q)$ is nonzero modulo $q$ by the geometric sum.
- At a large prime value of $G$, the two coordinates in its sum of
  squares are nonzero and unequal. Thus doubling by taking their sum
  and absolute difference preserves positivity. Scaling absorbs the
  remaining square factors.
- Independently of the prime-value hypothesis, for every bound $B$ one
  can replace $t^2$ by a prime $s>B$ chosen by Dirichlet's theorem.
  Both odd factors are 1 modulo 4, the second has no prime divisor
  at most $B$, and $s$ occurs exactly once. This includes $m=-32$ at
  $p=5$, where the odd-$x$ approach in note #798667 fails. The bound
  is fixed before choosing $s$, so this does not exclude larger bad primes.

For irreducibility, $G(t)=(-b)^{p-1}\Phi_p(1-2t^2/b)$. After the
invertible affine substitution in $\Phi_p$ and monic normalization, the
constant term is $p$ times a nonzero rational square. The degree is even,
so the norm of a root is that same nonsquare. The root cannot be a
square in the field it generates. This proves irreducibility under the
quadratic substitution, and $t=2u+1$ preserves it.

Run `bash problems/a266314/check.sh` from the repository root with the
cached Lean and Mathlib installation and upstream statements. The script
checks the axiom reports. The open upstream declaration is used for
its type only. The hypothesis `PrimeValues` remains an argument to the
theorem even though the axiom report contains only standard axioms.

## The nonsquare condition in H3

The [H3 reduction](../../reductions/oeis-a266314.R1.H3.R1.lean) adapts
both polynomial constructions to the stricter nonsquare requirement.
For a perfect power target it asks for one prime value of the cyclotomic
factor at an index $u>|b|$. For other targets it asks for one prime
value of the normalized binomial at $u>|m|$. Lean proves irreducibility,
absence of fixed prime divisors and the required signs and residues.
The existence of those prime values remains conditional.

In each case the constructed value is $2^k t^2 r$ with $t>0$ and
$r$ prime congruent to 1 modulo 4. Its valuation at $r$ is
$2v_r(t)+1$, even when $r$ divides $t$. This rules out squares.
Every prime $q$ congruent to 3 modulo 4 has valuation $2v_q(t)$.
The non-power case uses $t=1$. The argument therefore meets both
requirements of H3 without imposing a coprimality condition on $t$.

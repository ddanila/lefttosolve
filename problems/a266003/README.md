# A266003 has no congruence obstruction

[OEIS A266003](https://oeis.org/A266003) asks whether every integer is
a value of $F(x,y,z)=x^4-y^3+z^2$ on nonnegative integers.

[Local.lean](Local.lean) proves that for every integer $m$ and every
positive integer $n$ there are $0\le x,y,z<n$ with $F(x,y,z)\equiv m$
modulo $n$. The witnesses may vary with the modulus. This leaves the
existence of a single triple giving equality open.

## Proof

1. [Smooth points](../../proofs/oeis-a266003.R1.H1.lean). Over a prime
   field each nonzero value has at most $d$ distinct $d$th roots.
   The images of the fourth, third and second power maps therefore have
   total size at least $3+(p-1)(1/4+1/3+1/2)\ge p+2$.
   Two applications of Cauchy–Davenport show their sum is the field.
   Negating the cube variable gives the desired sign. For $p>3$ a
   nonzero target has a nonzero partial derivative at any solution.
   For zero, use $(0,1,1)$. Lean checks the small fields of orders 2
   and 3 directly, including the derivative condition.
2. [Lifting and CRT](../../reductions/oeis-a266003.R1.lean). Take a
   direction whose derivative is 1 modulo $p$. At modulus $q=p^k$,
   move along it by $qe$, where $e=(m-F)/q$. All terms of degree at
   least two in the shift vanish modulo $pq$, and the derivative is
   unchanged modulo $p$. Combine prime powers coordinate by coordinate.
3. [Natural representatives](Local.lean). Reduce each integer coordinate
   to its least nonnegative representative. The combined theorem uses
   only `propext`, `Classical.choice` and `Quot.sound`.

## Remaining step

H2 asks for an integral local-global principle on targets without a
nontrivial twelfth power divisor. For $m=d^{12}q$, a representation of
$q$ scales by $(d^3,d^4,d^6)$. Descent on the absolute value and the
zero triple handle the remaining targets. The local argument gives no
uniform control on the sizes of the representatives as $n$ grows.

To check the combined result in a Lean environment with Mathlib, compile
the upstream statement as `OMAStatements.S_oeis_a266003`, the reduction as
`OMAReductions.R_oeis_a266003_R1` and the H1 proof as `SmoothPoints`.
Run `lean -DautoImplicit=false problems/a266003/Local.lean` with these
modules on the Lean search path.

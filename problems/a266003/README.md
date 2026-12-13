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

## Exact representations and a degree obstruction

[Linear.lean](Linear.lean) gives exact solutions for a family of integers.
For natural k and t and integral r with t² + 2r ≥ k⁴, take

    x = kt
    y = t² + 2r − k⁴
    z = |t³ + (3r − 2k⁴)t|.

Then x⁴ − y³ + z² = (k⁸ − 3r²)t² − (2r − k⁴)³. With k = 1,
r = 0 gives t² + 1 and r = 1 gives −2t² − 1 for every positive t.

**Degree two is optimal for these degree limits.** The theorem
`A266003.noAffine` rules out a nonconstant affine output over ℚ
for *any* polynomials x, y, z of degrees at most 1, 2, 3 respectively.
This includes smaller degrees and places no sign conditions on the inputs.

For quadratic y, comparison of the leading terms forces the square
of the leading coefficient of z to equal the cube of that of y.
A rational affine change of parameter then gives y = t² + a.
The coefficient of t⁵ forces the normalized cubic to have the form
z = t³ + bt + c. Write x = kt + h. Vanishing of the coefficients
of t⁴ and t² requires

    k⁴ − 3a + 2b = 0
    6k²h² − 3a² + b² = 0.

For nonzero k, put w = (a + k⁴)/(2k⁴) and H = h/k³. Substitution
gives 3w² = 1 + 6H². Clearing denominators gives 3W² = D² + 6V².
Reduction modulo 3 forces 3 to divide D. Dividing by 3 then gives
W² ≡ 2V² modulo 3, forcing both W and V to be divisible by 3.
Descent on |D| gives a contradiction. Lean handles k = 0 and
lower-degree y separately by taking finite differences.

Run `lake env lean -DautoImplicit=false problems/a266003/Linear.lean`
with the pinned Mathlib. The file prints the axioms of both results.
Higher-degree parametrizations and constructions that vary with the
target remain possible.

## Cubic and quartic inputs

[Quartic.lean](Quartic.lean) strengthens the degree obstruction.
For arbitrary rational polynomials of degrees at most **3, 4, 4**,
respectively, if

$$x(t)^4-y(t)^3+z(t)^2=mt+n$$

for every rational $t$, then $m=0$. Replacing $y$ by $-y$ gives
the same restriction for the all-plus expression in
[Sun's rational 4-3-2 problem](https://mathoverflow.net/questions/415268).
Desk notes #2403598 and #2403752 by @wtho704 motivate looking first for
signed representations. The result only excludes a uniform affine
identity of these degrees. It leaves individual representations,
rational functions and higher degrees open.

If the cubic coefficient of $x$ vanishes, the top coefficients force
the degrees back down to the bounds in `Linear.lean`. Otherwise the
leading coefficients $A,E$ of $x,y$ satisfy $A^4=E^3$. Substituting
$t\mapsto(A/E)t-B/(3A)$, where $B$ is the quadratic coefficient of
$x$, gives

$$x=t^3+at+b,\quad y=t^4+ct^2+dt+e,\quad z=gt^4+ht^3+it^2+jt+k.$$

The degree-twelve and degree-eleven terms cancel. Eleven evaluations
recover the remaining coefficients by interpolation. The top three give
$c=4a/3$, $d=4b/3$, $e=(2a^2+3g^2)/9$. If $g=0$ or $b=0$, the
remaining equations force zero slope directly. Otherwise solve for
$h,i,j,k$ in descending order. The degree-three and degree-two
equations reduce to simultaneous polynomial equations in $a/g$ and
$b^2/g^3$. Explicit Bézout identities eliminate the second variable.
One branch contradicts positivity and the other requires a rational
root of a degree-eighteen polynomial. Its homogenization vanishes
modulo 11 only when both inputs vanish, impossible for a reduced fraction.

Run from the repository root with the pinned Lean and Mathlib environment.

```bash
set -e
d=$(mktemp -d .oma/quartic.XXXXXX)
cp problems/a266003/{Linear,Quartic}.lean "$d/"
export LEAN_PATH="$PWD/$d:$LEAN_PATH"
for f in Linear Quartic; do
  scripts/capped.sh lean -j3 -DautoImplicit=false -o "$d/$f.olean" "$d/$f.lean"
done
```

The axiom report for `QuarticObstruction.noAffine` lists only
`propext`, `Classical.choice` and `Quot.sound`.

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

## One denominator for every target

The [six-prime reduction](../../reductions/oeis-a266003.R1.H2.R1.lean)
proves that for every integer m there are natural numbers x, y, z with

    x⁴ − y³ + z² = B¹² m,    B = 16,791,852 = 2² · 3 · 7 · 11 · 17 · 1069.

Thus (x/B³, y/B⁴, z/B⁶) gives a nonnegative rational point for every
target, with denominators bounded independently of m.

The construction uses @vavo’s affine identity and fixed multiplier idea
in [desk notes #2516459 and #2516557](https://lefttosolve.com/p/oeis-a266003).
The degrees (3,4,6) lie outside the obstructions above. The identity
has output −D(t+32) with D = 2¹⁶ · 3⁴ · 7² · 11¹² · 17⁹ · 1069¹².
Choose B so D divides B¹² and substitute t = −32 − (B¹²/D)m.
For m ≤ 0 the equation forces y ≥ 0. For positive m write t = −1000 − u
with u ≥ 0. Expanding y in u gives positive coefficients. Absolute
values handle the two even powers.

It remains to show that representability of p¹²m implies representability
of m for each prime dividing B. H1 handles 2 and 3, H2 the other four.
Applying the implication twice for 2 and once for each odd prime suffices.
Dividing coordinates directly would require divisibility by p³, p⁴ and
p⁶ respectively. The construction does not supply that divisibility.
See also @BlackCatAndWhiteRabbit’s scaling obstruction in note #2527435.

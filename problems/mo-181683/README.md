# MO 181683 · A subquadratic bound for the gap

The [original conjecture](https://mathoverflow.net/questions/181683)
asks whether coprime integers $r>s>0$ with $4r^2s\mid(r-s)^4-1$
must satisfy $r-s=1$ or $2r>3s$.

For a putative counterexample put $d=r-s$ and $h=3s-2r$.
[AndrewG179's reduction](https://github.com/lefttosolve2/open-math-agents/pull/119589)
gives $2d<11h^2$. For the tail $h>2048$,
[The-Little-Bee's quotient step](https://github.com/lefttosolve2/open-math-agents/pull/243512)
retains the integer $e=7h-6d+432c$, where $c=(d^4-1)/(4r^2s)$.
The [new reduction](../../reductions/mo-181683.R2.H2.R1.H2.R1.lean)
adds four necessary inequalities proved in [Lean](../../proofs/mo-181683.R2.H2.R1.H2.R1.H1.lean).

$$
d^3 < 4500h^5,\qquad d^5 < 51h^8+10^6d^4.
$$

For $d>10^6$ the first cubic gives $(d-10^6)^5<51h^8$, hence
$d=O(h^{8/5})$. The bound applies to the whole tail. For instance at
$h=10000$ the original quadratic inequality permits $549999999$,
while the second inequality permits at most $5730229$.
This comparison precedes the divisor tests.

## How to find the auxiliary forms

Write $R=2(3d+h)^2(2d+h)$ and $N=198h^2d^2+100h^3d+14h^4-216$.
Then $eR=N$. For degree $k$, take a homogeneous polynomial $F(d,h,e)$
and form $R^k F(d,h,N/R)$. Initially ignore the constant $-216$ in $N$.
Set the coefficients of the highest powers of $d$ to zero by linear
algebra. In degree two cancel through degree four in $d$, and in degree
three cancel through degree five. Restore the constant before estimating.

For example, the quadratic form is
$107811(11h^2-2de)-142659he-1552e^2$.
Substitution of $e=7h-6d+432c$ makes this a multiple of four.
For the first cubic, choose a linear combination of the two remaining forms
so the leading terms from both the homogeneous part and the restored
constant are positive. The resulting form in the proof is a multiple
of 216. For $d\ge h$ write $G=FR^3/216$. Direct polynomial expansion
shows $G>0$ and $d^5G<(51h^8+10^6d^4)R^3$. Since $F/216$ is a
positive integer, $G\ge R^3$. For $d<h$ the inequality is immediate.

## A second cubic and a quartic

The second cubic cancels through degree four in $d$. This improves
the decay but loses the sign. Substituting $e=7h-6d+432c$ makes the
form $144P$, with

$$
P\equiv 3d^3+3d^2h+3dh^2+4h^3+3h^2c\pmod 9.
$$

If $P=0$, reducing modulo three forces $3\mid h$. Reducing again
modulo nine forces $3\mid d$. This contradicts
$d^4-1=4(3d+h)^2(2d+h)c$ modulo three. Thus the cubic is either at
least 144 or at most $-144$. Expanding in the two cases gives
$d<270000000000$ or $d^2<133h^3$, respectively. For instance at
$h=10^9$ the new cutoff is $364691650576209$, down from
$551460023985849$ using the first cubic.

The quartic cancels through degree four in $d$ as well. In the proof
we use integer coordinates $d,h,c$ and clear the denominator
$W=4(3d+h)^2(2d+h)$ with $Wc=d^4-1$. The resulting polynomial in
$d,h$ has only one negative coefficient, the constant term. Grouping
terms in powers of $h^4-16$ proves positivity and gives

$$
d^9 < 3\cdot10^{19}h d^8 + 2\cdot10^{11}h^{13}.
$$

If $d\ge 6\cdot10^{19}h$, the first term is at most half the left
side, so $d^9<4\cdot10^{11}h^{13}$. Otherwise the linear bound applies.
This yields $d=O(h^{13/9})$. The constant is large, so both cubics
remain useful at smaller scales.

The official checker accepted the reduction and H1 on December 15
against the staged parent blob `cf740ba413`. Wait for #243512 before
filing the reduction, then for the reduction before filing H1. H2
still requires excluding solutions inside the smaller interval.

## Mixed sixth and second degrees

[The sextic](Sextic.lean) gives an additional necessary condition

$$d^{14}<5·10^{37}h^{20}+4·10^{47}h^7d^9+3·10^{50}d^{12}.$$

At least one summand exceeds a third of the left side. Dividing by the
corresponding power of d leaves one of the following inequalities.

$$d^{14}<15·10^{37}h^{20},\quad d^5<12·10^{47}h^7,\quad d^2<9·10^{50}.$$

The maximum exponent of h after taking roots is $10/7$, below $13/9$.
The constants matter. At $h=10^{100}$ the quartic is stronger. At
$h=10^{200}$ the quartic permits d up to about $1.395·10^{290}$
and the sextic only about $3.314·10^{289}$. These cutoffs compare the
two polynomial inequalities in isolation.

To reproduce the form, take the 28 monomials $c^i d^j h^l$ of total
degree 6 or 2 with $j<4$. The relation $d^4=Wc+1$ eliminates higher
powers of d. Replace each monomial by $(d^4-1)^i W^{6-i}d^j h^l$.
Set the coefficients of $d^a h^{24-a}$ for $5≤a≤24$ and
$d^a h^{20-a}$ for $14≤a≤20$ to zero. The resulting 27 linear
constraints have a one-dimensional nullspace. Clear denominators,
divide out the common factor and choose the sign making the coefficient
of $d^4h^{20}$ positive.

The quadratic terms cancel errors caused by the constant in $d^4-1$.
Grouping by powers of $h^4-16$ makes the remaining coefficients positive
in both the expansion of $PW^6$ and the difference between the proposed
upper bound times $W^6$ and $d^{14}PW^6$. Integrality then gives $P≥1$.
The argument leaves smaller values of d unresolved.

Run `scripts/capped.sh lean -j3 -DautoImplicit=false problems/mo-181683/Sextic.lean`
in the upstream mathlib environment. Lean 4.33.1 checked the standalone
theorem with only propext, Classical.choice and Quot.sound. The staged
reduction and its H1 proof are unchanged.

## Excluding rational slopes inside the range

[Slopes.lean](Slopes.lean) gives a restriction independent of the
large-d estimates. For every integer $j≥0$ and $1≤b<d$,
a candidate satisfying the upstream defect equation and residue must obey

$$d<7b^3(bh-jd)^2.$$

Thus for fixed d and b the distance from $bh$ to the nearest multiple
of d must exceed $\sqrt{d/(7b^3)}$. For example, with $d=7000000$,
h must be more than 1000 away from **every** multiple of d. The
condition with $b=2$ also rules out $|2h-jd|≤353$ for odd j.
In particular, if $bh≡±1\pmod d$ then $7b^3>d$.

To see why, put $s=2d+h$, $a=2b+j$ and $t=bs-ad$. The congruence
for e and the defect equation give $d^4-1=4(s+d)^2sc$ with c a
positive integer. Since s is coprime to d and $0<b<d$, t cannot vanish.
Assume $7b^3t^2≤d$. Then $7b^3≤d$ and $7t≥-d$. In particular $a<d$,
since otherwise $2bs≥d^2$, contradicting $4s^3<d^4$ after cubing.

Define the integer
$$E=4a^2(a+b)^3c+b^3((3a+b)t-a(a+b)d).$$
For $W=(ad+t)((a+b)d+t)^2$ the exact identity is
$$EW=b^3(t^2N-a^2(a+b)^3),$$
where
$$N=(3a+b)t^2+(8a^2+8ab+2b^2)dt+(6a^3+10a^2b+5ab^2+b^3)d^2.$$
Expanding in the nonnegative variables $a-2b$, $b-1$, $d+7t$ and d
gives $(a+b)^3d^2<N$ and $dN<7W$. The first makes E positive.
The second yields $dE<7b^3t^2≤d$, impossible for a positive integer E.

Run `scripts/capped.sh lean -j3 -DautoImplicit=false problems/mo-181683/Slopes.lean`
in the upstream mathlib environment. Both axiom checks report only
propext, Classical.choice and Quot.sound. The intervals between the
excluded neighborhoods remain open.

## Continued fractions for the nonminimal Pell branch

The [new upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/56d976e198a1da164612500acb4b3e49e9341e88/reductions/mo-181683.R1.H2.R1.H3.R1.lean) gives a separate route through simultaneous Pell solutions. This section uses the local variables of its H2, so h here is **not** the gap parameter from the opening section. Put

    F(t) = (1 + (t+h)²)(t²−1) − h².

A counterexample in this branch requires h ≥ 3, 0 < x < c, c² < 2x², h³ dividing Δ = c²−x², h⁴ < 17Δ, and

    x⁴ F(c/x) = e h²,    e ∈ {−1,1}.

### An unbounded spacing constraint

Let α be the unique root of F between 1 and √2. The endpoint signs are opposite, and for t ≥ 1 the derivative exceeds 2h². The polynomial is monic with integer coefficients, so α is irrational. Also h divides x⁴+e by the equation and h³ dividing Δ. Hence x is coprime to h. Any common prime divisor of c and x would divide h by the displayed equation, so c/x is reduced.

The mean value theorem gives

    0 < |α − c/x| < 1/(2x⁴).

In particular c/x must be a continued fraction convergent by Legendre's criterion. To see the criterion here, write the reduced fraction using its two finite continued fraction expansions. In either expansion its preceding convergent a/b has b < x, since x > 1. Appending a real tail greater than one covers the open interval from c/x to (c+a)/(x+b). The two intervals lie on opposite sides by the alternating determinant identity. Each has length 1/(x(x+b)) > 1/(2x²), so one contains α.

For two solutions c/x and C/X at the same h with X > x, put D = |cX−Cx| ≥ 1. The error bound implies

    D < X/(2x³) + x/(2X³).

First X > x³, since otherwise the right side is at most 1/2 + 1/(2x²). Then 2Dx³ < X + x⁴/X³ < X + 1. Integrality yields **X ≥ 2Dx³ ≥ 2x³**. If the two ratios agree modulo h³, which makes sense because x and X are units there, D is a multiple of h³ and the gap improves to X ≥ 2h³x³.

### Exact finite check

[quartic.py](quartic.py) excludes this branch for 3 ≤ h ≤ 10,000 and x ≤ 10^64. It evaluates x⁴ F(c/x) with integers. From successive convergents a/b and c/x the next partial quotient is the largest k for which (a+kc)/(b+kx) stays on the side of α containing a/b. The intermediate fractions move monotonically toward c/x, and the next complete quotient lies strictly between k and k+1. The script doubles the trial coefficient then bisects. If the denominator bound truncates a step, it tests the last in-range intermediate fraction as well.

Run from the repository root.

```sh
scripts/capped.sh /usr/bin/time -v python3 problems/mo-181683/quartic.py 10000 1$(printf '%064d' 0)
```

The check found zero hits in 5.02 seconds with peak memory 14,876 KiB. An independent check bracketed α between consecutive multiples of 2^−600 for h from 3 to 103 and for 1000, 9999 and 10000. Both endpoints gave identical convergent lists through denominator 10^64, all included by the search. This external check leaves unbounded h and x and the simultaneous least-solution branch unresolved.

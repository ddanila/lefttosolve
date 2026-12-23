# A fixed denominator detects departures from a short recurrence

**23 December 2026.** On a hypothetical rational orbit put
$Y_i=G_i u_i$, where $G_i=\prod_{j<i}g_j$ and $u_i/v_i$ is the reduced
tail. Use natural logarithms. Write $D_i$ for the consecutive
three-by-three Hankel determinant of $Y$, and $H_i=Y_iY_{i+2}-Y_{i+1}^2$.

**Paper result for review.** Fix $0<\gamma<\sqrt6$. For every sufficiently
late index $i$, if

$$Y_{i+25}-2Y_{i+13}+Y_{i+1}\ne Y_{i+24}-2Y_{i+12}+Y_i,$$

there is a $j$ with $|j-i|\le40\log Y_i$ such that

$$|D_j|>\exp\!\left(\gamma\sqrt{\log Y_i\,\log\log Y_i}\right).$$

One entering denominator gives an exact modular test for the displayed
inequality at every position in a long interval, including across
cancellations. This implication uses the local interpolation argument
from [EventPower](EventPower.md), without the quadratic-tail exclusion.
It leaves open how often the test fails and whether failure costs any
cancellation. Section 4 describes the distinction.

## 1. What the endpoint charge measures

For a fixed start $m$ put
$B_k=\prod_{m\le i<m+k}b_i$, $P_k=\prod_{m\le i<m+k}g_i$,
$R_0=0$ and $R_{k+1}=b_{m+k}R_k+B_k$. Thus $R_k$ is the sum of
the products obtained by omitting one factor from $B_k$. Iterating
the reduced tail identities gives

$$B_kv_m=P_kv_{m+k},\qquad B_ku_m=P_ku_{m+k}+v_m R_k.$$

Write $n=m+k$ and $Z=v_nu_m-v_mu_n$. It follows that
$P_k Z=v_m^2 R_k$. This works at $k=0$ as well. In particular
$g_m(v_{m+1}u_m-v_mu_{m+1})=v_m^2$.

The smallest positive $C$ such that $v_m^2\mid CZ$ is

$$C(m,n)=\frac{v_m^2}{\gcd(v_m^2,Z)}
        =\frac{P_k}{\gcd(P_k,R_k)}.$$

Indeed $v_m^2\mid tZ$ iff $P_k\mid tR_k$, by multiplying through by
the other positive denominator. At a prime $p$, the recovered exponent
is exactly $\max(0,\nu_p(P_k)-\nu_p(R_k))$ for $k>0$.
This handles all prime powers. For one step $C=g_m$. In a clean
interval $v_m^2\mid Z$ and $C=1$. Even a clean single step has
$Z=v_m^2$, so an automatic extra power of $v_m>1$ is impossible.

For example, $5/12-1/4-1/8=1/24$ has successive costs 8 and 2.
Here $R_2=12$ and $C=4$, whereas the squared numerator encounter
is 1. This is a finite arithmetic example without the input bands.
For windows ending by $N$ of step multiplicity at most $W$,
$\prod C\mid G_N^W$. The same holds for the product of the windowwise
lcm of $C$ and the squared encounter, because both divide that window's
cost. Multiplying the two charges without accounting for shared prime
powers would double count. Singletons already recover the entire
budget. A new lower bound on $C$ must come from restricting the data.

[CrossCost.lean](CrossCost.lean) checks transport, the exact charge,
the clean case, the one-step recovery and the overlap and sparsity
bounds for $C$. See [Aggregate](Aggregate.md) and [SkipWindows](SkipWindows.md)
for encounters and overlapping windows.

## 2. A test using one entering denominator

For every fixed integer $K\ge1$ and exponent $t\ge1$, eventually for
all $0\le k\le K2^m$ we have $Y_{m+k}^t<v_m$. Indeed, apply the
existing prefix bound with exponent $t(K+1)$ and use
$m+k\le(K+1)2^m$ and $2^{2^m}\le v_m$. Transport gives

$$Y_{m+k}=B_kY_m\bmod v_m,\qquad
  P_ku_{m+k}=B_ku_m\bmod v_m$$

as least nonnegative residues. Also $b_jY_j\equiv Y_{j+1}\pmod{v_m}$
for $j\ge m$. Equal input residues in this interval give equal
adjacent ratios when both successors are in range, by cross
multiplication and the size bound. Adjacent equal input residues are
therefore impossible by eventual nonzero minors. The determinant of
the trace $B_kY_m$ is congruent to $D_{m+k}$ modulo $v_m$.
[OriginResidue.lean](OriginResidue.lean) proves these statements.

The following test needs neither $Y_m$ nor a list of cancellations.
For a sequence $f$, write

$$L_k(f)=f_{k+25}+2f_{k+12}+f_{k+1},\qquad
  R'_k(f)=f_{k+24}+2f_{k+13}+f_k.$$

For $k+25\le K2^m$ and $i=m+k$,
[OriginContrast.lean](OriginContrast.lean) proves

$$ L_k(B)\equiv R'_k(B)\pmod{v_m}
    \quad\Longleftrightarrow\quad L_i(Y)=R'_i(Y). $$

Multiplication by $u_m$ is invertible modulo $v_m$. It converts the
two sides into the corresponding sums on $P_k u_{m+k}$. Each sum
is less than $v_m$ by the square bound and eventual escape. Multiplying
the equality by $G_m$ gives the result. In fact at a failure the gcd
of $v_m$ with the input contrast divides the absolute difference of
the two small sums. This observation alone supplies no lower bound on
the charge. The [compatibility argument](Decisive.md) explains why
replaying the orbit's own congruences cannot contradict it.

## 3. Why a long interval with small determinants has this recurrence

Put $R=\log Y_i$ and $L=\lfloor20R\rfloor$. Assume every determinant
in $|j-i|\le40R$ has magnitude at most
$K_0=\exp(\gamma\sqrt{R\log R})$. Heights throughout this interval
and any fixed number of extra positions are $Y_i^{1+o(1)}$ uniformly,
since the adjacent log increments tend to zero. Also $R=o(i)$.

**Local use of interpolation.** For all $i-1\le j\le i+L$ we have
$D_jD_{j+2}=D_{j+1}^2$. Otherwise, along a sequence of exceptions
apply [Section 3 of EventPower](EventPower.md#3-longer-windows-remove-the-jump-assumption-paper)
at $j$. Its interval of radius $12\log Y_j+10$ lies inside the assumed
window. Choose $\gamma<\gamma'<\sqrt6$ to absorb the uniform change
of scale. The proof from the small central minor to the contradiction
uses only the upper bound on this interval. In particular it never
uses (Q) or any hypothesis on how the exceptions were found.

**Finite geometric propagation.** The interior determinants
$D_i,\ldots,D_{i+L+1}$ either all vanish or have fixed ratio
$s=\pm1$. A zero propagates forward using the geometric equations,
and a nonzero first interior value forces all subsequent ones nonzero.
A nonzero geometric integer word with reduced ratio $p/q$ has
$q^{L+1}$ dividing the initial value and $|p|^{L+1}$ dividing the
last. Here $K_0<2^L$. This step and the resulting signed recurrence
are in [QuietBlock.lean](QuietBlock.lean).

If these determinants vanish, the [flat block theorem](FlatBlock.lean)
applies. Indeed the adjacent bands, exact steps and unequal neighbours
hold eventually and both endpoint minors have magnitude at most
$Y_i^{2+o(1)}<2^L$. The heights are arithmetic or two-periodic, so
the claimed equality follows.

**Integrality for the nonzero case.** Write $x_j=Y_{i+j}$. Signed
rigidity gives rationals $a,b$ with

$$x_{j+3}=s x_j+a x_{j+1}+b x_{j+2}\qquad(0\le j\le L+2).$$

Let $w_j=(x_j,x_{j+1},x_{j+2})^t$ and let $T$ be the companion matrix
taking $w_j$ to $w_{j+1}$. The lattice generated by $w_0,w_1,w_2$
has index $|D_i|$. Adjoin $w_3,\ldots,w_{L+2}$ successively. Every
strict enlargement divides the index by at least two, so some step
leaves the lattice unchanged. At that step $T$ maps every old
generator into the old lattice. In a basis of that full-rank lattice
its matrix is integral. Hence $z^3-bz^2-az-s$ has integer coefficients.

**Archimedean bound.** With $W_j=[w_j,w_{j+1},w_{j+2}]$ we have
$T^L=W_LW_0^{-1}$ and $T^{-L}=W_0W_L^{-1}$. Their maximum row sums
are at most $18Y_i^{3+o(1)}$ by the cofactor formula and nonzero
integer determinants. All roots and their inverses thus have modulus
at most $\exp(3/20+o(1))<6/5$. The trace and inverse trace give
$|b|,|a|\le3$. Dividing the recurrence by $x_0$ at $j=0$ now forces
$a+b=1-s$ by integrality and adjacent-ratio convergence.

The remaining quadratic factor is $z^2-(b-1)z+s$. For $s=1$ the
root bound forces $|b-1|\le2$, since larger integral magnitudes give
a root of magnitude at least $(3+\sqrt5)/2$. For $s=-1$ it forces
$b-1=0$ since a nonzero value gives a root of magnitude at least
$(1+\sqrt5)/2$. Thus the jumps $e_j=x_{j+1}-x_j$ satisfy
$e_{j+2}=(b-1)e_{j+1}-s e_j$. For these six cases
$e_{24}-2e_{12}+e_0=0$, as verified in Lean. Equivalently, the second
difference with spacing 12 is constant between consecutive positions.
Applying the same argument at each eligible interior position gives
a polynomial of degree at most two on each residue class modulo 12
there. This proves the claimed implication by contraposition.

## 4. Counting and checking the missing implication

For a fixed $m$ in the horizon theorem, take any set $S$ of failed
input tests at $k$ with $k+25\le K2^m$. Set $r=\max_{k\in S}
\lceil40\log Y_{m+k}\rceil$ for nonempty $S$. There are at least
$\lceil |S|/(2r+1)\rceil$ distinct witnessing determinants in the
interval enlarged by $r$ at both ends, since a given witness can serve
at most $2r+1$ centres. Each clears the threshold for at least one of
its centres. On the full horizon $r=o(2^m)$ by $\log Y_n=o(n)$.
To count only witnesses within the original horizon, retain centres
whose entire neighbourhoods lie inside it. This is a conditional
frequency estimate. It is not a bound on gaps for arbitrary paths.

[The executable](cross_cost.py) holds each starting state fixed while
extending it. At index 4 enumerate $16\le u\le64$,
$|b-65536|\le8$, $0<8|w-u|\le u$, $\gcd(w,u)=1$ and $v=bu-w$.
Choose the nearest next input to $(v+u)/u$ with ties up, enforce the
same signed height band and the $7/8$ to $9/8$ input band, and reduce
the new tail exactly. The band makes the choice unique whenever it
passes. Stop at failure or depth eight. No paths at different starts
are concatenated.

| Quantity | Count |
|---|---:|
| Origins | 5,032 |
| Prefixes at depths 1, 2, 3, 4, 5 | 5,032, 1,095, 98, 6, 0 |
| Endpoint charge higher than squared encounter | 1,740 |
| Equal | 4,479 |
| Lower | 12 |
| Endpoint charge strictly below full cost | 507 |
| Nonzero determinants at depth four | 6 |
| Of these, cancellation-free | 2 |

Depth four is the first determinant, not a 26-height contrast.
[The tests](test_cross.py) exercise the contrast separately on the
six exact recurrence types with synthetic modular traces. They also
cover empty and repeated windows, hidden prime powers and a fixed
origin $27/1769227$ with four successive costs $1,1,1,4$.

The outstanding step is to force enough **paid** windows. In
particular, even if a failed test implies a nearby large determinant,
the determinant may occur on a clean window. The [earlier controls](EventCosts.md)
allow the starting state to change. What is still needed is a bound
on repeated large determinants with the same entering state and a
small total product of cancellations. Neither the new congruence nor
the finite search supplies that bound.

# A uniform obstruction for moving algebraic phases

**Status.** The finite approximation and separation lemmas are checked
in [Lean](MovingPhase.lean). The applications of the quantitative
Subspace Theorem below are paper arguments, not Lean theorems. They
give a uniform length bound for varying periodic words of bounded
phase degree, and a proposed extension to arbitrary small-height
algebraic phases. Neither proves unrestricted Erdős 263(i).

## 1. From windows to distinct approximations

Let $A_i=2^{2^i}$ and use the exact [window](Frontier.lean) equations.
A positive phase $H_i$ along the word satisfies
$H_i^2=X_i H_{i+1}$ and $7/8\le H_i/X_i\le9/8$.
Write $S_i=2A_i H_i$, $C_i=2b_i X_i-X_{i+1}$ and $q_i=C_i/S_i$.
No periodicity is required. With endpoint $N=n+k$ we require the
phase conditions on $[n,N)$, including the equation to the next value.
For a window at $n$ we have $X_i\le2^i$ by induction.

For $i\ge3$ the integer edge equation gives

$$
 q_{i+1}-q_i^2=\frac{2X_iX_{i+2}-X_{i+1}^2}{S_i^2}
 \in[1/(32A_i^2),1/A_i^2]
$$

when both indices are interior. Lean proves the following statements.

* If $i+4\cdot2^i<N$, then $|q_i-1|<8/A_i^2$.
* If $i+1+4\cdot2^{i+1}<N$, then $q_i<1$ and $q_i<q_{i+1}$.
  The correction dominates the next error because $A_{i+1}=A_i^2$.
  Thus all the approximations in a sufficiently long initial segment
  are distinct after normalization.
* In the second case with $i\ge4$, $S_i$ cannot be integral. Its distance
  above the integer $C_i$ would lie strictly between zero and one.
  This also applies at the center of the [half-history test](HalfHistory.md).

The strict inequality matters. A count of rational lines cannot rule
out a single line containing many rescalings of the same approximation.

## 2. Periodic words of varying degree

Suppose the window starting at $s\ge6$ follows a periodic word of
period $r$ whose cyclic adjacent ratios satisfy the band. The periodic
extension defines $H_i$ by

$$ H_i^{2^r-1}=\prod_{j=0}^{r-1} X_{i+j}^{2^{r-1-j}}. $$

The phase bounds follow by averaging log ratios with weights
$2^{-j-1}$, whose weighted mean index is one. Let $d$ be the least
positive integer with $H_s^d$ rational. It is odd, divides $2^r-1$,
and equals the degree. Indeed taking the field norm of this power
shows $H_s^{[\mathbb Q(H_s):\mathbb Q]}$ is rational by positivity
and absolute values, and the reverse inequality follows from the
binomial. All phases are algebraic integers. The rational case is
already excluded by Section 1 with sufficient room.

For $d>1$ put $t=\operatorname{ord}_d(2)\le d$. Whenever
$i=s+jt$, the recurrence implies $H_i/H_s=a_i/b'_i$ is rational
in lowest terms. Since both $d$th powers are integers, $a_i\le H_i$
and $b'_i\le H_s$. This is the important uniformity step. The cost
of the rational multiplier does not grow like the degree of the
iterated recurrence.

Use [Bugeaud and Evertse, Corollary 5.2, equations (5.10)–(5.13)](https://arxiv.org/pdf/0709.1560#page=9)
with target $\xi=H_s$, $S_1=\varnothing$, $S_2=\{2\}$,
$f_\infty=3/2$, $f_2=3/4$, $\epsilon=1/4$. For each usable index take
the **unreduced** pair

$$ x=b'_i C_i,\qquad y=2a_i A_i. $$

The cited result is for integer pairs and counts lines. Its hypotheses
follow from $2A_i\le y\le A_i^{9/8}$ and $H_s\le(9/8)2^s$:

$$ |\xi-x/y|<8H_s/A_i^2\le y^{-3/2},\qquad
 |y|_2\le(2A_i)^{-1}\le y^{-3/4}. $$

Indeed $2a_i\le(9/4)2^i\le A_i^{1/8}$ and
$8H_s\le A_i^{5/16}$ for $i\ge6$. The absolute multiplicative
height of $H_s$ is $H_s$ itself, since it is integral and all
conjugates have the same modulus. Thus $y>\max(2H_s,2^{16})$.
The ratios $x/y=H_s q_i$ are strictly increasing by Section 1.

Let $B(d)$ be the ceiling of (5.13) with the above epsilon. The
number of usable returns is at most $B(d)$, **independently of the
word, its period, its field and its coefficients**. In particular with
$J=tB(d)$ the number of edges obeys

$$ k\le J+4\cdot2^{s+J}. $$

Otherwise the $B(d)+1$ indices from $s$ through $s+J$ give too many
lines. For period two this handles all cube classes at once, since
$H_s^3=X_s^2 X_{s+1}$. It also covers periodic phases in any fixed
number field by bounding $d$ by the field degree. The constants are
enormous. The gain over the [previous result](HalfHistory.md) is
uniformity, not a practical cutoff. The same proof works with any
return schedule of small rational multiples meeting the displayed
height and denominator bounds.

## 3. Beyond periodicity: a bounded-degree argument for review

Here is a separate derivation using [Bugeaud and Evertse, Theorem 5.1](https://arxiv.org/pdf/0709.1560#page=8).
It avoids a fixed-field assumption *between* windows. We spell out
the exceptional-subspace step since a finite union alone is insufficient.
Use absolute logarithmic Weil height $h$ throughout this section.

**Claim.** Fix $D\ge1$ and $\delta=1/(1000(D+1)^4)$. For all sufficiently
late indices, a collection of distinct indices $i$ with real nonzero
$\alpha_i$ in one number field of degree at most $D$, satisfying

$$ h(\alpha_i)\le\delta\log A_i,\qquad
 0<|\alpha_i-c_i|\le A_i^{-3/2},\qquad c_i=C_i/(2A_i),\quad C_i\in\mathbb Z, $$

has cardinality bounded in terms of $D$ alone. The field may depend
on the collection. All lower thresholds below depend only on $D$.
It suffices to treat arbitrary finite collections.

**Coordinates.** If $r\le D$ independent targets $\beta_1,\ldots,\beta_r$
at or before $i$ span $\alpha_i$ over the rationals, write
$\alpha_i=\sum u_j\beta_j$. Then

$$ h(u_j)\le 2r^2\delta\log A_i+2\log(r!)\le 3D^2\delta\log A_i. $$

Indeed the matrix of all embeddings of the basis has rank $r$ by
separability. Choose a nonsingular minor and apply Cramer's rule.
Each determinant has height at most the sum of the heights of its
entries plus $\log(r!)$, by the local triangle inequalities and the
product formula. This uses absolute heights, so passing to a normal
closure costs no field-dependent constant.

**Induction on rational rank.** Rank zero has no indices. For rank $r$,
take the shortest initial segment reaching rank $r$. Its part before
the last index is bounded by induction. Keep a basis from this segment.
For every subsequent index, clear denominators by writing
$u_j=a_j/b$ with a common positive $b$ obtained by multiplying the
reduced denominators. Thus $b,|a_j|\le A_i^{6D^3\delta}$.
Use integer vectors

$$ x=(b C_i, 2A_i a_1,\ldots,2A_i a_r),\qquad \Psi(x)=\|x\|_\infty. $$

We have $2A_i\le\Psi\le A_i^{1+1/(32r)}$, using
$|\alpha_i|\le A_i^{D\delta}$. At infinity take the forms
$x_0-\sum\beta_jx_j,x_1,\ldots,x_r$, at 2 the coordinate forms.
Both determinants equal one. There are at most $r+2$ distinct forms,
their coefficient fields have degree at most $D$, and their joint
coefficient height bound $H$ can be taken as
$\exp(\sum h(\beta_j))\le A_i^{r\delta}$.
Hence (5.8) holds for late indices.

Use exponents $-1/3,1,\ldots,1$ at infinity and
$0,-1+1/(8r),\ldots,-1+1/(8r)$ at 2. The first real form is at
most $2b A_i^{-1/2}\le\Psi^{-1/3}$. The final $r$ coordinates
have 2-adic absolute value at most $(2A_i)^{-1}\le\Psi^{-1+1/(8r)}$.
The sum of exponents is $-5/24$. Theorem 5.1 therefore covers these
vectors by at most $M_r(D)$ proper rational subspaces, taking the
ceiling in (5.9) with dimension $r+1$, $R=r+2$ and $\epsilon=5/24$.

**Removing exceptional subspaces.** Project a subspace to the last $r$
coordinates. A proper projection puts its targets in smaller rational
rank, covered by induction. For full projection the subspace is the
graph of a rational linear functional. Thus on its indices $c_i$ is
a fixed rational linear function of $\alpha_i$ in the chosen basis.
If the targets there span rank $r$, take their first spanning basis.
The indices before the last basis index again have rank at most $r-1$.
Choose $g$ with $2^g\ge100D^2$. For any index $i$ at least $g$ later
than the last basis index, express $\alpha_i$ in **this new basis**.
The same coordinates express $c_i$ in terms of the corresponding
earlier $c_j$. Since $h(c_j)\le2\log A_j$ for late $j$, we get

$$ h(c_i)\le(3D^3\delta+2D\,2^{-g})\log A_i+\log D
 < (\log A_i)/(4D). $$

But $\alpha_i-c_i\ne0$ has degree at most $D$. Its absolute value
is at least $\exp(-D(h(\alpha_i)+h(c_i)+\log 2))>A_i^{-3/2}$,
a contradiction. This argument does not bound the unknown coefficients
of the exceptional graph. It eliminates them by interpolation.
A sufficient count is $F_0=0$ and
$F_r=F_{r-1}+1+M_r(D)(F_{r-1}+g)$.

**Application.** Let $s$ be late and $[\mathbb Q(H_s):\mathbb Q]\le D$.
If $h(H_s)\le(\delta/2)\log A_s$, the phase recurrence keeps all
later targets in that field. Since $X_j\le2^j$,

$$
 \frac{h(H_i)}{\log A_i}\le\frac{h(H_s)}{\log A_s}
 +\sum_{j=s}^{i-1}\frac{j}{2^{j+1}}
 \le \delta/2+(s+1)/2^s\le\delta.
$$

Section 1 supplies the required nonzero errors at indices with
$i+1+4\cdot2^{i+1}<N$. Thus a block with more than $F_D$ such
indices cannot start at that small-height algebraic phase.
In particular, for an infinite admissible orbit the true phase
$H_i=\prod_{j\ge0}X_{i+j}^{2^{-j-1}}$ either has degree above $D$
(including transcendental values) or has height greater than
$(\delta/2)\log A_i$ at every sufficiently late index. Convergence of
the product and the phase bounds follow from the ratio band.

## 4. Adversarial checks and the remaining gap

Run `python3 moving_phase.py` and `python3 -m unittest test_moving_phase`.
The seeded search lifts modular solutions separately at each prime,
including repeated visits, and independently verifies divisions modulo
the full product. A failed simple-root search is inconclusive. The
starting input at index 12 is the least lift above or equal to the
backward grid target times $A_{12}$. Directed enclosures check the
input band as in [the history tests](HalfHistory.md). The additive
correction is smaller than one grid unit. The periodic extension is
used for the phase only. No infinite input path is claimed.

* Twelve complete periods for each length 2 through 12 pass, with
  phase degrees $2^r-1$. Four additional alternating examples have
  distinct cube classes. Integral-phase controls use cubed heights.
* Replacing just one 337 by 353 in 40 alternating heights 337,349
  gives a valid 40-edge window with two closing heights. Its periodic
  closure degree jumps from 3 to $2^{40}-1$ because 353 occurs once.
  A short Hankel recurrence away from the defect does not force low
  degree. The prime supports alone do not control the exponents.
* All these prime words have adjacent gcd one. They give no charge
  to cancellation. The earlier $2.75\times10^{17}$ example starts
  alternating near absolute index 129, far below even $2^{129}$
  remaining edges. It does not challenge the periodic upper bound.

The [moving-hyperplane formulation](https://arxiv.org/pdf/1902.09109#page=10)
uses a number field and nondegeneracy conditions. The quantitative
argument instead fixes the forms within each rank step and handles
degeneracy explicitly. [Bugeaud's survey](https://irma.math.unistra.fr/~bugeaud/travaux/ApplQSST1.pdf)
explains the connection with digit complexity. Here the unusually good
binary approximations are to different numbers. No quantitative
Subspace Theorem implementation was found in the pinned Mathlib
number-theory sources. The external counting and height arguments
remain separate from the Lean audit.

**Missing implication.** There is no proof that an unrestricted rational
orbit must supply bounded-degree, small-height phases. A bounded real
value does not bound Weil height, and a short period with one defect
can already have enormous algebraic degree. The next question is
whether the reduced-tail arithmetic forces small-height approximants
in a common bounded-degree field on sufficiently many indices. That
weaker condition would suffice for the rank argument even without
exact periodicity.

# How long can a history through a strict minimum survive?

Erdős 263(i) remains open here. We have an exact reformulation in Lean,
a family of long finite witnesses and a paper bound for fixed periodic
patterns. The finite witnesses each use one initial input. Different
lengths may require different inputs.

## An equivalent target (Lean)

Use $A_i=2^{2^i}$, $B_i=b_i/A_i$ and the [window](Frontier.lean) heights
$X_i$. Compute $G_i=\gcd(X_i,X_{i+1})$ and $u_i=X_i/G_i$.
[HalfHistory263.target](HalfHistory.lean) proves that unrestricted
irrationality is equivalent to the following exclusion.

For **all sufficiently large** $m$, there is a precision $d$ such that
for every delay $L$, all sufficiently large $k$ admit no window from
$n=\lfloor m/2\rfloor$ through $m+k$ satisfying

* $|A_i/b_i-1|<1/(d+1)$ for $m+L\le i\le m+k$,
* $u_i\ge r_i$ and $b_i X_i\ge A_i G_i r_i$ for $m\le i\le m+k$,
  where $r_m=u_m$ and $r_i=u_m+1$ for $i>m$.

The height cap $2^n$ applies to the initial pair. The whole history
uses the same recurrence. Precision precedes delay and can depend on
the center. A sparse set of empty centers would not suffice here.

On a converging path, pair uniqueness identifies the reduced height with
the numerator of the reduced rational tail eventually. This numerator
escapes, so one can take the **last** visit to a future minimum arbitrarily
late. The gcds form a divisibility chain. A floor $u_j\ge r$ for all
$j\ge i$ therefore gives $X_j\ge G_i r$. If $B_i X_i<G_i r$, the
[deadline lemma](Locked.lean) forces a later violation. This explains
why the second inequality uses the current gcd, even after cancellation.
The other implication follows from [finite seed exclusion](FiniteTarget.lean).

## Exact searches and a lower bound (Python plus paper)

Run `python3 half_history.py` and `python3 -m unittest test_half_history`.
The census groups the [progression count](decisive.py) by maximum initial
height and bit length of $b_n X_n-X_{n+1}$. These are coarse windows
before the minimum filter. At start 3 both groups die at the first
edge. At 4 the only depth-seven group is (10,20), empty at eight.
At 5 the run stops at four edges with 27 surviving groups out of 38.
Those are censored observations, not maximum lifetimes.

The adversarial search uses $m=2n$. Here $K$ counts additional edges
after the first $n+2$ edges, so the endpoint is $m+2+K$.

| Start $n$ | Center $m$ | Certified $K=\lfloor2^n/(n+3)\rfloor$ | CRT bits for explicit $K=64$ |
|---:|---:|---:|---:|
| 48 | 96 | 5,519,117,190,405 | 5,250 |
| 56 | 112 | 1,221,315,153,219 | 6,594 |
| 64 | 128 | 275,324,538,413,575,397 | 8,066 |

The table uses random seed 263. Every row passes the strict test with
$d=14,L=0$. All adjacent gcds equal one. The default heights are squares.
At 48 the variant `build(48, mixed=True)` produces pairwise coprime
nonsquares in the distinct part, so the square class changes at **every**
step including the entire alternating continuation. It achieves the same
bound. Thus neither transitions between square classes nor long histories
alone enforce positive cancellation per event on this scale.

The large numbers use the following symbolic argument. Python checks its
finite hypotheses and directly replays every modular division and input
interval at shorter lengths. No primality test is trusted.

### Arithmetic construction

Index the word locally from zero. The first $n+3$ heights are pairwise
coprime. After $X_n$ alternate $y=X_{n+1}$ and $z=X_{n+2}$, both
above $1.01X_n$. All heights are below $2^n$ and the largest divided
by the smallest is below $17/16$. For an initial reserve $t$ set

$$ Z_0=t,\qquad Z_{j+1}=Z_j(Z_j+X_{j+1})/X_j. $$

At each $1\le j\le n+2$ the verifier checks a root of
$Z_j(t)+X_{j+1}$ modulo $p$, with derivative a unit. Here $X_j=p$
or $p^2$, and the earlier denominators are invertible. Simple roots
lift to every power by Newton iteration, also for composite $p$ with
unit derivative. At the final two entries the verifier also checks a
root of $-1$ with odd modulus, hence a simple root.

Put $a=\lceil K/2\rceil$, $c=\lfloor K/2\rfloor$. At $y$ prescribe
$Z_{n+1}+z\equiv yI\pmod{y^{a+1}}$ with $I^2=-1$ modulo $y^a$.
At $z$ prescribe $Z_{n+2}+y\equiv zJ\pmod{z^{c+1}}$ similarly.
Both right sides vanish modulo the corresponding base $p$, so the
same simple roots lift. CRT on $t=b_0 X_0-X_1$ gives one initial
input class modulo

$$ M=\left(\prod_{j=1}^{n+2}X_j\right)y^a z^c. $$

Here $b_0$ denotes the input at absolute index $n$. Inductively each
division is exact. We have $y^a\mid b_{n+1}^2+1$ and
$z^c\mid b_{n+2}^2+1$ in local indices. The first alternating edge
$(b_{n+1}+b_{n+2})z=(b_{n+1}^2+1)y$ transfers the first congruence
unchanged to $b_{n+2}$ by coprimality. Each next step consumes one
copy of its divisor and preserves the other modulus. Indeed if
$D\mid b^2+1$ and $v\mid D$, the next input
$b'=x(b^2+1)/v-b$ satisfies $b'\equiv-b\pmod{D/v}$.
Apply this with $D=y^a z^c$ and continue. [Alternator.lean](Alternator.lean)
checks the local loss and the two-step propagation for integral edges.

### One fixed numerical lift

Let $h=n+2+K$. Work backwards from $R_h=X_h$ with
$R_j=\sqrt{X_j R_{j+1}}$. The ideal inputs $B_j^*=R_j/X_j$
obey $B_{j+1}^*=(B_j^*)^2 X_j/X_{j+1}$ and lie between $16/17$
and $17/16$. Take the least initial input in the CRT class at or
above $A_n B_0^*$. Its normalized error is at most $M/A_n$.

While in the coarse band, the quadratic term multiplies input error
by less than 3, and the additive correction is below $2/A_n$.
Thus errors stay below $4^h M/A_n<2^{-16}$ by induction, since
$M<2^{nh}$, $M\ge2$ and $(n+2)h+16<2^n$ in each row.
This closes the band induction and gives $15/16<B_j<15/14$.
Also $R_j\ge1.01X_n$ after the center and
$R_n\ge\sqrt{1.01} X_n$. The perturbation is below $2^{-16}X_j$,
so even the extra unit in the strict barrier is covered.
The explicit short checker uses a rounded backward target and verifies
the resulting input directly by outward interval arithmetic.

## An upper bound for a fixed periodic word (paper)

Fix a periodic positive integer word with consecutive ratios in the
coarse band. A window following this word starting at absolute index
$s$ has **fewer than $9\cdot2^s$ edges for all sufficiently large $s$**.
The threshold can depend on the word. This is a separate argument from
the lower bound, whose periodic part starts much later than its history.

Define $H_i=\prod_{j\ge0}X_{i+j}^{2^{-j-1}}$. For period $r$,
$H_i^{2^r-1}=\prod_{j<r}X_{i+j}^{2^{r-1-j}}$, so these finitely
many numbers are algebraic. Also $H_i^2=X_iH_{i+1}$ and
$7/8\le H_i/X_i\le9/8$ by summing the weighted log ratios.
Write $C_i=2b_i X_i-X_{i+1}$ and $q_i=C_i/(2A_i H_i)$. Then

$$ q_{i+1}=q_i^2+
 \frac{2X_iX_{i+2}-X_{i+1}^2}{4X_i A_i^2 H_{i+1}}. $$

The correction lies strictly between zero and $1/A_i^2$ by the
ratio bounds. For $A_i\ge16$, $7/10\le q_i\le 9/7$.
[PeriodShadow263.shadow](PeriodShadow.lean) proves that if at least
$4\cdot2^i$ edges remain then $|q_i-1|<8/A_i^2$ after substitution
of these bounds, since $(3/2)^4>4$. Apply this at $s$ and $s+1$.

For an irrational phase $H_s$, the approximation
$|C_s/(2A_s)-H_s|<8H_s/A_s^2$ contradicts
[Ridout's restricted-denominator theorem](https://mathworld.wolfram.com/RidoutsTheorem.html)
for sufficiently late starts. After reduction the denominator is a
power of two, and the error is eventually below its inverse to the
power $3/2$. Repeated use of a fixed fraction is impossible as the
error tends to zero. A rational phase is an integer by the monic
equation, as is the following phase. Then $|C_i-2A_iH_i|<16H_i/A_i$
forces equality at both indices for large starts, contradicting the
positive correction. This last case works even for varying words when
both phases are integral and $16H_i<A_i$. The irrational case lacks
uniformity as the phase varies.

## What survives the literature checks

* [Ingram and Silverman](https://arxiv.org/abs/0707.2505) obtain primitive
  divisors for iterates of a fixed rational map with a suitable fixed
  point. Here the coefficients vary with the heights. A new prime of
  a reserve also need not cost any cancellation.
* [Kovač and Tang](https://arxiv.org/abs/2607.28387) optimize best
  Egyptian underapproximations. There is no optimality premise here.
  The backward square-root comparison above works for a prescribed word.
* The [shared-drop argument](SharedDrop.md) uses [FKM](https://people.math.ethz.ch/~kowalski/weights-over-primes.pdf)
  for a fixed degree. Rechecking the critical-value argument gives the
  invariant interval $(-0.3H^2,0)$ and simple roots after removing bad
  primes. Progression filtering requires the additive twists described
  there. The bounds depend on degree, which doubles at each step.
  This yields no uniform relation between history length and height.
  The examples here are independent of that application of FKM.

None of these results supplies a converging infinite orbit or excludes
one. The next missing estimate is uniform control of the approximation
to a **varying** phase over long histories. Fixed precision survival
alone cannot decide the quantifiers in the Lean criterion.

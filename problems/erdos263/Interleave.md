# What a failed spacing-12 test can cost

**23–24 December 2026.** On a hypothetical rational orbit put
$G_i=\prod_{j<i}g_j$, $Y_i=G_i u_i$, and define

$$C_i=Y_{i+24}-2Y_{i+12}+Y_i,\qquad F_i=C_{i+1}-C_i.$$

The [earlier input test](OriginContrast.md) detects $F_i\ne0$ using
one entering denominator. This round gives an exact relation with
cancellation, a bounded exclusion for interleaved polynomial heights,
and a limitation on any approach using fixed windows alone.

## An exact accounting identity (Lean)

[FirstCost](FirstCost.lean) proves

$$\gcd(Y_i,Y_{i+1})=G_i,\qquad
 g_i=\frac{\gcd(Y_{i+1},Y_{i+2})}{\gcd(Y_i,Y_{i+1})},\qquad
 G_N=\prod_{\substack{0\le i<N\\F_i\ne0}}g_i.$$

Indeed $\gcd(u_i,g_i u_{i+1})=\gcd(u_i,b_i u_i-v_i)=1$.
Every height strictly after $i$ is divisible by $G_{i+1}$.
Consequently $F_i/G_i\equiv-u_i\pmod{g_i}$, which is coprime
to $g_i$. A single equality $F_i=0$ forces $g_i=1$.
The same reasoning applies to any integer relation with coefficient
$\pm1$ on the first height. The identity records all costs on the
failed tests, including any whose windows extend beyond $N$.
It gives no positive lower bound per failure.

For a fixed entering $m$, the two adjacent gcds can also be taken on the
least residues of $u_m B_k$ modulo $v_m$ from the earlier test. Over the
exponential horizon these are exactly $Y_{m+k}/G_m$, so the common
factor cancels in the ratio. This recovers the costs without factoring
the entering denominator. Combining this with the subexponential budget
shows that for each fixed $\delta>0$ only $o(N)$ failed starts can
have $\log g_i\ge\delta$. This bound concerns **paid** starts only.

## A shorter test when spacing 12 misses a change

Let $D_i$ be the consecutive three-by-three Hankel determinant and set
$J_i=D_iD_{i+2}-D_{i+1}^2$. Form a trace $T_k=Y_m B_k$ from the
products of inputs starting at $m$. For each fixed $K$, all sufficiently
late $m$ and $0\le k\le K2^m-2$,
[SevenTest](SevenTest.lean) proves

$$v_m\mid J_k(T)\quad\Longleftrightarrow\quad J_{m+k}(Y)=0.$$

This test uses the entering height as well as the denominator.
The determinant congruence follows from transport. For the size
bound take $t$ the largest of the three heights at the determinant
starts. Eventually $|D_j|\le Y_j^4$ and $2t^8<t^9<v_m$ by the
horizon estimate. No cancellation-free assumption is needed.

Under the explicit hypothesis (Q) from [EventPower](EventPower.md)
excluding eventual ordinary quadratics, Lean proves infinitely many
failures of this seven-height test with $k=0$ as $m$ varies.
Indeed eventual geometric propagation implies bounded determinants,
then [signed rigidity](EventSign.lean) excludes both possible signs.
(Q) still relies on the [paper argument](QuotientProof.md).

### Frequency on the exceptional branch (paper)

If $F_i=0$ eventually then [Interleave](Interleave.lean) gives a
common integer $h$ and phase coefficients $B_r,C_r$ such that

$$2Y_{n+r+12k}=h k^2+B_r k+C_r,\qquad 0\le r<12.$$

It also proves eventual absence of cancellation, independently via
divisibility of a fixed nonzero difference. For $h<0$ positivity fails.
For $h=0$ escape forces positive slopes. Adjacent-ratio convergence
makes every slope equal, so all jumps are bounded, impossible.
Thus $h>0$.

Each $D_i$ is now a polynomial of degree at most six on each phase,
and each $J_i$ has degree at most twelve there. Under (Q), at least
one phase has a nonzero polynomial for $J_i$. On that phase at most
twelve positions can have $J_i=0$. Hence the set of failures has
lower density at least $1/12$ on this branch, even though no late
step pays cancellation. Also some phase of $D_i$ is nonconstant:
if all twelve were constant, the determinants would be bounded and
the jumps $O(\sqrt{Y_i})$, contradicting the conditional Lean power
alternative. Thus $|D_i|\gg\sqrt{Y_i}$ on at least one full late phase.
These statements describe necessary conditions if that branch exists.

More generally, on any interval $[l,r]$ where $F_i=0$, the same
quadratic interpolation works through $r+25$. If a phase contains
one nonzero $J_i$ with $[i,i+6]\subseteq[l,r+25]$, at most twelve
eligible starts on that phase can be zero. If all $J_i$ vanish, the
finite geometric and lattice arguments of [OriginContrast](OriginContrast.md)
apply with their length and height conditions. This gives a count
on regular runs, without assuming independent trials.

## Excluding bounded families of twelve quadratics

Use a global integer variable $t$ and phase $r=t\bmod12$. After a
fixed shift, clearing denominators and a common scaling, the preceding
formula takes the form

$$P_r(t)=A t^2+B_r t+C_r.$$

Here $A,B_r,C_r$ denote the **new** integer coefficients in the global
variable. The [finite sieve](phase_mod.py) excludes every sequence with

$$1\le A\le8,\qquad |B_r|\le3,\qquad |C_r|\le6$$

on all twelve phases, including shorter periods. The result also
excludes rational rescalings and shifts of these sequences. The box is
a real restriction. There is no bound here on general coefficients.

### Preliminary exclusions

Adjacent coincident polynomials $P_r(t)=P_{r+1}(t+1)$ contradict
eventual unequal neighbours. A rational root on any branch is also
impossible. Once $g_i=1$ permanently, all later $v_j$ retain every
earlier input prime. A prime already dividing $v_j$ cannot divide
$b_j$, since that would divide $u_{j+1}$ as well as $v_{j+1}$.
The inputs therefore supply arbitrarily large fresh primes. For a
rational root, every sufficiently large prime admits arbitrarily late
zeros of that phase by CRT with 12, avoiding the fixed denominators
and scale. This contradicts coprimality.

More generally every sufficiently large input prime must make **all**
twelve discriminants nonsquares. In particular no product of an odd
number of these discriminants can be a rational square. This restriction
does not depend on the coefficient box.

### Two ways to test transitions

At a root of $P_r$ write $w,x,0,z$ for the values at shifts
$-2,-1,0,1$ using the corresponding phases. The seed identities are
homogeneous in the heights and denominator states. Thus one may use
the integer $P_r$ directly even if a common scale is not invertible
modulo a test prime. With $s$ the state at shift $-1$ and $a$ the
state at $-2$, [PhaseWord](PhaseWord.lean) proves the necessary identities

$$s^2=-xz,\qquad (2a+x)^2=x^2+4ws.$$

1. **Finite fields.** For every prime $5\le p\le251$ and each root
   modulo $p$, CRT aligns the root with its phase arbitrarily late.
   Require the first square on every triple. Require both squares on
   each four-phase extension, allowing both signs of $s$. Degenerate
   divisors may be skipped, which only enlarges the candidate set.
   Remove vertices without incoming or outgoing edges until stable.
   Enumerate all closed walks of length 12 in the remaining graph.
2. **Quadratic fields.** [The independent search](phase_sieve.py)
   works in $\mathbb Q(\sqrt{B_r^2-4AC_r})$. The
   [two-branch Chebotarev argument](GenusTwo.md) gives the same
   necessary square conditions there. In particular the product of
   the two neighbouring norms must be square. For common leading
   coefficient the right norm at one phase equals the left norm
   at the next by the symmetry of the quadratic resultant and
   translation. Hence all twelve nonzero edge norms belong to one
   rational square class. The code uses this for pruning, then tests
   both square conditions exactly. It counts labelled cycles by
   propagation of integer path counts.

The finite-field route suffices on its own. Its surviving graph has
only the following six labelled walks. A final root test uses a
three-step word, with phase zero at the root.

| $A$ | $B$ | $C$ on even and odd indices | Prime | Root |
|---:|---:|---|---:|---:|
|4|−2|−1, −1|29|3|
|4|2|−1, −1|29|17|
|5|0|−1, −4|59|22|
|5|0|−1, −2|71|46|
|5|0|−4, −1|11|5|
|5|0|−2, −1|13|4|

The quadratic-field method yields exactly the same six walks.
Lean checks each final word with the division-free evaluator from
[CoverWord](CoverWord.lean). The finite graph coverage, the general
number-field argument and the frequency count are outside Lean.

## A clean obstruction for every fixed length (paper)

For every fixed edge count $k\ge25$, tolerance $\epsilon>0$ and
$0<\eta<3$, there are arbitrarily late finite exact windows with

* all relative input and height errors below $\epsilon$,
* every available spacing-12 contrast and every $J_i$ nonzero,
* $|D_i|>Y_i^{3-\eta}$ at every available position,
* every transition clean.

This sharpens the [offset construction](EventCosts.md). As there,
start with rational offsets 0 and 1. When adding the next offset
$c_{j+1}$, specialize the current height $c_j$ to zero by subtracting
it from all the previous offsets. Iterate the denominator word with
first input $t$. The new offset $c_j-z_j(t)$ is a nonconstant
polynomial in $t$ tending to positive infinity. Keep all existing
two-by-two minors and three-by-three determinants on the offsets
nonzero. A new $F_i$ depends linearly on the newest entry with
coefficient one. A new $J_i$ has coefficient $D_i H_{i+2}$ there,
nonzero by construction. Thus each additional restriction excludes
only finitely many $t$ and one can keep the offsets increasing.

Scale to integer offsets $c_j$ and choose a large positive integer
translation $T$. Since the finitely many tests are nonzero at
translation zero, avoid their finitely many bad translations. Now take

$$Y_j=1+M(T+c_j)$$

with $M$ an arbitrarily large multiple of the common clearing factor
and every positive offset difference. Any prime dividing a difference
of two heights divides $M$, hence divides no height. Earlier
specializations remain valid modulo $Y_j$ by common scaling, with
all earlier divisors invertible. Impose $b_0\equiv t_j\pmod{Y_j}$
for $1\le j\le k$ by CRT. This gives exact integer inputs as in
the original construction. Consecutive coprimality ensures clean
transitions. The tests on $Y/M$ tend to their nonzero values on
$T+c_j$. In particular $|D_i|$ grows like a positive constant
times $M^3$ while $Y_i=O(M)$. First take $T$ large for the relative
errors over this fixed length, then $M$ large, then the starting
index sufficiently late to make the CRT adjustment negligible
relative to the prescribed input. This also permits any fixed
positive power of $2^n$ as a starting height cap.

This construction varies the origin. It rules out a fixed positive
charge for any fixed number of consecutive failures, even with the
stated determinant threshold. It supplies no infinite counterexample
and gives no uniform control on the required starting index as a
function of length.

### A replayable 64-step example

[The certificate](clean_contrast.json) gives the starting index 450,
66 heights and 64 congruences. [The verifier](clean_contrast.py)
checks pairwise coprimality and propagates the specialized state
forward modulo every interior height. It checks all 41 spacing-12
contrasts, 60 seven-height tests and 62 determinants, the latter
against $Y_i^2$. No primality test is trusted. The generator's
probable-prime filter only helps find modular square roots.

To interpret this as one exact finite path, let $A=2^{2^{450}}$
and let $b_0$ be the least CRT solution at or above $A$.
The product of interior heights bounds $b_0-A$. Set
$z_0=b_0Y_0-Y_1$, $z_{j+1}=b_jz_j$ and
$b_{j+1}=(z_{j+1}+Y_{j+2})/Y_{j+1}$.
The modular checks prove each division exact by induction.
The resulting states satisfy $\gcd(z_j,Y_j)=1$ including the last
state, so subtracting each reciprocal gives the next reduced fraction
without cancellation.

For $k=64$, set $S=2^{2k+30}$. The verifier bounds the initial
relative input error by $1/S$ and each relative height change by
$1/S$. If the input error is at most $E/S<1$ then the next is at
most $(3E+3)/S$ by

$$b_{j+1}=b_j^2Y_j/Y_{j+1}-b_j+Y_{j+2}/Y_{j+1}.$$

Indeed the ratio is below one and the last two terms after dividing
by $A_{450+j}^2$ cost at most $2/S$. The integer majorant stays below
$2^{-20}$ after normalization. This avoids constructing any of the
doubly exponential inputs. The certificate check is in the test suite.
Running the generator separately rewrites the certificate.

## Implication for the unrestricted question

The clean examples invalidate any uniform local charge based solely
on clusters of the two tests and determinant size. Even a potential
continuous at the limiting normalized state cannot pay a fixed amount
on each such finite cluster, since both endpoints can converge to
that state. This limits adaptations of the optimal-control approach in
[Kovač and Tang](https://arxiv.org/abs/2607.28387), which studies best
Egyptian underapproximations. The [bounded-visits upstream result](https://github.com/lefttosolve2/open-math-agents/pull/325362)
does not impose a global cost for these windows.

The exact identity in Section 1 reduces the target to growth of the
adjacent gcd along a **single** trajectory. The old overlap bound
already permits measuring several windows without repeated charging.
Neither the bounded phase sieve nor an infinite sequence of nonzero
$J_i$ forces that growth. The clean infinite branch and the case of
sparse cancellations remain open.

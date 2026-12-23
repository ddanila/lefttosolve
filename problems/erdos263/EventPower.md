# Large determinants forced by small-minor rigidity

**23 December 2026.** Write $Y_i$ for the scaled positive integer
heights, $H_i=Y_iY_{i+2}-Y_{i+1}^2$ and $D_i$ for the three-by-three
consecutive Hankel determinant. All logarithms in this note are natural.

Suppose $Y_i\to\infty$, $Y_{i+1}/Y_i\to1$, the $H_i$ are eventually
nonzero, and upward jumps are unbounded on every tail. Use the following additional hypothesis.

**(Q)** There are no $n$ and integers $A,B,C$ such that
$2Y_{n+j}=A j^2+Bj+C$ for every $j\ge0$.

The scaled orbit of a
rational counterexample has the first four properties in Lean.
For (Q) we rely on the [computer-assisted argument](QuotientProof.md)
pending review. Negative leading coefficient contradicts positivity
and zero contradicts unbounded jumps.

* **Lean theorem under these hypotheses.** Infinitely often
  $2^{20}D_i^2>Y_i$ or $128|Y_{i+1}-Y_i|^3>Y_i^2$.
* **Further paper result for review under the same hypotheses.** Even
  without an extra jump condition,
  $$\limsup_{i\to\infty}
    \frac{\log(1+|D_i|)}{\sqrt{\log Y_i\,\log\log Y_i}}\ \ge\ \sqrt6.$$
  In particular the determinants are unbounded. The resulting lower bound along a subsequence exceeds
  every fixed power of $\log Y_i$ and is below every positive power of $Y_i$.

Neither conclusion alone rules out an irregular rational counterexample.

## 1. Why there have to be infinitely many failures of geometric propagation

Call $i$ a failure when $D_iD_{i+2}\ne D_{i+1}^2$. The two condensation
identities in [EventCosts](EventCosts.md) give

$$ H_iH_{i+2}-H_{i+1}^2=Y_{i+2}D_i,\qquad
   D_iD_{i+2}-D_{i+1}^2=H_{i+2}T_i $$

with $T_i$ integral. Thus at a failure $|H_{i+2}|\le2K^2$ if the three
determinants have magnitude at most $K$.

If there were only finitely many failures, $|D_i|$ could never rise
strictly on the resulting geometric tail. A rise would propagate with
a fixed factor $q>1$, whereas $|D_i|\le Y_i^4$ eventually, and
$Y_{i+1}^5/Y_i^5\to1$. Comparing $|D_i|/Y_i^5$ with its value at a
late index contradicts its convergence to zero. Hence the integer
magnitudes stabilize. Either all are zero or the sign ratio is fixed.

The constant case violates (Q) by [EventLimit](EventLimit.lean).
For alternation, signed rigidity gives
$Y_{i+3}+Y_i=aY_{i+1}+bY_{i+2}$ with fixed rational $a,b$.
Divide by $Y_i$ to get $a+b=2$. Then
$Y_{i+2}+(1-b)Y_{i+1}-Y_i$ is constant. Dividing again gives $b=1$.
Consequently $Y_{i+2}-Y_i$ is fixed, making the jumps two-periodic.
This contradicts unbounded jumps. The Lean components are
[EventSign](EventSign.lean) and [EventBarrier](EventBarrier.lean).

## 2. A square-root bound or a large jump

Here is the finite argument underlying [EventPower](EventPower.lean).
Suppose both inequalities in the Lean theorem fail eventually.
Write $a_i=|H_i|$. Call the rise from $i$ to $i+1$ steep if

$$1024 a_{i+1}\ge2048 a_i+Y_{i+1}.$$

Use the same rule for a fall in the reverse direction. From
condensation, ratio convergence and the determinant bound, eventually
$2^{22}(a_{i+1}^2-a_i a_{i+2})\le Y_{i+1}^2$. For a steep rise,
put $a,b,c=a_i,a_{i+1},a_{i+2}$ and $y,z=Y_{i+1},Y_{i+2}$.
Then $4az<3by$ since $2z\le3y$. If $1024c<2048b+z$,
then $1024(b^2-ac)\ge by-az>by/4\ge y^2/4096$, impossible.
This works in reverse too.

A late steep rise would force perpetual doubling, contradicting
$a_i\le Y_i^3$ eventually by the same growth comparison as before.
A steep fall propagates backwards to the fixed beginning of the tail,
so its larger minor is bounded there while the required height diverges.
Thus neither occurs sufficiently late.

Now at a late failure take $T=Y_i$. The five heights through $i+4$
are between $T/2$ and $2T$. The central minor has magnitude at most
$T/262144$. Absence of steep steps twice on either side makes all five
minors smaller than $T/32$ in magnitude. The jump bound gives
$32|Y_{j+1}-Y_j|^3\le T^2$ for these five indices. With
$e_j=Y_{j+1}-Y_j$ and $c_j=e_{j+1}-e_j$ we have

$$Y_j c_j=H_j+e_j^2,\qquad
 Y_{j+1}(c_{j+1}-c_j)=H_{j+1}-H_j+e_{j+1}c_j.$$

For $i\le j\le i+3$ multiply the second equation by $Y_j$.
The right side now has magnitude at most $T^2/8+T^2/16$ by the first
equation and the jump bounds. A nonzero integer difference on the
left would cost at least $T^2/4$. The five curvatures agree, so the
three determinants equal $-c_i^3$, contradicting failure.

[EventSpread](EventSpread.lean) also gives an independent finite
test using three condensation inequalities on either side instead of
the steep-step argument. [EventGrowth](EventGrowth.lean) applies that
test for bounded determinants. It verifies eventual nonzero minors
on the scaled orbit using the exact edges, since equal consecutive
heights would propagate forever by divisibility and the ratio band.

## 3. Longer windows remove the jump assumption (paper)

Assume the asserted limsup is less than $\sqrt6$. Fix a positive
$\gamma<\sqrt6$ strictly above it. At arbitrarily late failures $i$ put
$Y=Y_i$, $R=\log Y$ and $L=\lfloor R/100\rfloor$. All estimates below
are uniform on the specified windows as these failures tend to infinity.

### A nearly geometric integer word

Since $\log Y_{j+1}-\log Y_j\to0$, we have $R=o(i)$ by summation.
For $|j-i|\le 12R+10$ we have $Y_j=Y^{1+o(1)}$, by summing the same
differences from $i$. In particular these indices exist, and for
sufficiently large failures we may use the common bound

$$|D_j|\le K:=\exp(\gamma\sqrt{R\log R})=Y^{o(1)}$$

throughout. This uses the strict slack in the choice of $\gamma$.
We have $a_j\le Y^{2+o(1)}$ and
$a_j^2-a_{j-1}a_{j+1}\le Y^{1+o(1)}$ in the interior.

Put $B=Y^{7/10}$. If $b=a_j\ge2a_{j-1}+B$ then
$a_{j+1}\ge2b+B$. Otherwise
$b^2-a_{j-1}a_{j+1}\ge bB-a_{j-1}B\ge B^2/2$, impossible.
The reverse implication with left and right exchanged also holds.
Such a step within distance $L+3$ of $i$ would give at least
$\lfloor10R\rfloor$ doublings in that direction, contradicting the
uniform upper bound. Starting at $a_{i+2}\le2K^2$ and moving both ways
therefore gives, for $0\le j\le L$,

$$a_{i+j}\le 2^{L+2}(2K^2+B)\le Y^{0.72}.$$

Set $q=Y_{i+1}/Y$. Adjacent ratios differ by
$H_j/(Y_jY_{j+1})$, so throughout the word they differ from $q$ by
at most $Y^{-1.28+o(1)}$. In the recurrence
$Y_{i+j+1}=qY_{i+j}+O(Y^{-0.28+o(1)})$,
the accumulated amplification is at most
$L\max(1,q)^L=Y^{o(1)}$. Thus

$$|Y_{i+j}-Yq^j|\le Y^{-1/5}\qquad(0\le j\le L).$$

### Integrality forces a polynomial of controlled degree

Take $m=\lfloor L/10\rfloor$. The $m$-th forward difference of this
word at any available position differs from $Yq^j(q-1)^m$ by at
most $2^mY^{-1/5}=o(1)$. The geometric term is also $o(1)$ since
$m\sim R/1000$ and $q\to1$. The differences are integers, hence zero.
Newton interpolation gives $Y_{i+j}=P(j)$ throughout, with
$d=\deg P<m$. A polynomial of degree at most two gives constant
determinants, so $d\ge3$.

Write $c=\Delta^d P(0)\ne0$ and $b=\Delta^{d-1}P(0)$.
Both are integers. The same error estimate applies at orders $d,d-1$.
Thus $Y|q-1|^d\ge1/2$ and

$$ |b|\ge Y|q-1|^{d-1}-o(1)\ge \tfrac14 Y^{1/d}.$$

### Two coefficients detect the height

Let $F(t)=\det(P(t+r+s))_{0\le r,s\le2}$. Replacing rows and columns
by successive differences makes the entries $\Delta^{r+s}P(t)$.
With $A=c/d!$ and $\tau=b/c-(d-1)/2$, the two highest terms of $P$
are $A(t^d+d\tau t^{d-1})$. For $k=0,\ldots,4$ the two corresponding
coefficients of $\Delta^kP$ divided by $A$ are
$(d)_k$ and $(d)_{k+1}(\tau+k/2)$, using falling factorials.
Terms below degree zero vanish. Expanding the determinant gives
$N=3d-6$ and

$$ F(t)=U(t^N+N(\tau+2)t^{N-1})+O(t^{N-2}),\qquad
 U=-2d^2(d-1)A^3.$$

Here the expansion denotes polynomial coefficients, without a uniform
estimate on lower terms. [EventDifference](EventDifference.lean)
verifies both determinant coefficient identities and the integer
difference error and vanishing lemmas. The remaining passage between
polynomials, asymptotics and the orbit is a paper argument.

Choose $s=\lfloor(L-4)/N\rfloor\ge1$. All $F(js)$ for $0\le j\le N$
are actual determinants bounded by $K$. With $\Delta_s$ denoting a
step of $s$, the top two differences at zero satisfy

$$ V=\Delta_s^N F(0)=N!s^N U,\qquad
 W=\Delta_s^{N-1}F(0)=\frac{V}{s}
 \left(\frac bc+\frac{5-d}{2}+\frac{(N-1)s}{2}\right).$$

Indeed the two identities follow by differencing $t^N,t^{N-1}$.
We have $|V|\le2^N K$, $|W|\le2^{N-1}K$. Put
$C_d=2d^2(d-1)N!/(2^N(d!)^3)$. Therefore

$$ C_d s^N |c|^3\le K,\qquad
 C_d s^N |c|^2 |b|\le O(L)K.$$

For the second inequality, solve for $Vb/c$ using $W$, noting
$sN\le L$ and $d\le L$. All implied constants here are absolute.

### The rate

Stirling's formula gives $\log C_d=d\log(27/8)+O(\log d)$.
In particular $C_d$ is bounded below by an absolute positive constant.
The first inequality forces $d=O(\sqrt{R\log R})$ since $|c|\ge1$.
The second and the lower bound on $|b|$ give

$$\log K\ \ge\ R/d+(3d-6)\log s-O(\log R).$$

Since $s\gg R/d$, we have
$\log s\ge(\tfrac12-o(1))\log R$. Also $\log s=O(\log R)$.
By the arithmetic-geometric mean inequality,

$$\log K\ge R/d+(\tfrac32-o(1))d\log R-O(\log R)
 \ge (\sqrt6-o(1))\sqrt{R\log R}.$$

This contradicts $\gamma<\sqrt6$. To see unboundedness alone, set
$K$ constant. Then the first coefficient bound forces $d$ bounded,
and the second gives $Y^{1/d}=O(L)$, which is impossible.
The entire longer-window argument
uses (Q) only in Section 1 to obtain arbitrarily late failures.

## 4. Controls and remaining gap

Run [event_power.py](event_power.py) and [test_power.py](test_power.py)
with the [regression commands](Mass.md). These are finite checks.

* For $n=16,64,256,1024,4096$, put $x=n^2+1$ and fix the middle
  triple $(x,x+n,x+2n+1)$ so $H_2=1$. Perturb the other four entries
  of the seven-term template in the script independently by at most
  three. Among 12,005 arbitrary words there are 12,000 failures, all
  with the central minor strictly smaller in magnitude than its
  neighbours. In 11,997 at least one of the three determinants clears
  the square-root threshold. The other three have a steep step.
* Separately, start at index 5 with $|b-2^{32}|\le256$,
  $16\le x\le256$, $8|x-y|\le x$, and coprime $x,y$. The signed
  transition and input bands allow 28 five-edge continuations.
  All have a failure and a determinant above threshold. Seven have
  a strictly smaller central minor.
* The [clean construction](event_control.py) at five edges and
  precisions 12, 24, 48, 96 bits gives three determinants above
  threshold and a failure in each case, with no cancellation.
  These starts vary. The tests also check the two strided difference
  identities over 198 choices of degree, stride and top coefficients.

Thus a large determinant alone cannot certify even one local
cancellation. A useful next test would condition on the **same entering
denominator across many windows** and prove that sufficiently many
large determinants force encounters with its prime support. Only
after such encounters are certified can the [overlap bound](SkipWindows.md)
accumulate losses. The limsup above supplies no count of such encounters
and gives no bound on gaps between large determinants.

## Independent checks and local consequence

For a separate leading-coefficient computation, the determinant of
the falling factorial matrix $((d)_{r+s})_{0\le r,s\le2}$ factors
into the row factors $1,d,d(d-1)$ times the Vandermonde determinant
on $d,d-1,d-2$. The latter is $-2$. For the next coefficient,
translate the input so that its second coefficient vanishes. For
the leading monomial alone, replacing $t$ by $-4-t$ reverses both
matrix axes and multiplies the determinant by $(-1)^{3d}$. Hence
the shift is 2. Every term using an input monomial of degree at most
$d-2$ loses at least two degrees after the row and column differences.
Translating back therefore gives the shift $\tau+2$ used above.
[The new tests](test_cross.py) check the leading computation by direct
binomial summation through degree 40, in addition to the earlier
strided checks.

The important uniformity check is that only the interval of radius
$12R+10$ is needed around each failure. The $2^{L+2}$ factor in
propagation costs $\log(2)/100$ in the exponent, leaving room below
$0.72$. The error amplification in order $m$ costs only
$\log(2)/1000$. Lower polynomial coefficients may grow with the
window, but the two top differences annihilate all degrees below
$N-1$. No uniform bound on those lower coefficients is required.
The [interval argument](OriginContrast.md) applies this local result
to bound the distance from a failed residue test to a large determinant.

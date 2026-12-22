# A terminal determinant test for Erdős 263(i)

For $A_i=2^{2^i}$, the unrestricted question asks whether positive integers
$b_i$ with $A_i/b_i\to1$ always give an irrational sum of reciprocals.
The following results constrain even **one** exceptional trajectory. They
leave open the existence of that trajectory.

## Signed motion and the lattice of heights

Write $x,y,z$ for consecutive seed heights, $b,c$ for consecutive inputs.
The [window](Frontier.lean) equation is $(b+c)y=b^2x+z$. Thus

$$b^2(y-x)-(z-y)=(b^2-b+1-c)y.$$

[SignedSeed](SignedSeed.lean) proves that the next error is the unique
centered representative of $b^2(y-x)$ modulo $y$ whenever the edge passes
the height test. In the search we reject zero and $8|z-y|>y$, so even a
tie at half the modulus is rejected. Then check $c$ against its input band.
For $d=\gcd(x,y)$ we have $d\mid z$. More precisely, on paper,

$$\gcd(y,z)=\gcd(y,b^2x)=d\gcd(y/d,b^2).$$

At each prime the gain in valuation is the smaller of $v_p(y/d)$ and
$2v_p(b)$. The replay checks this integer equality. Lean proves the
divisibility needed below.

## A necessary event on each convergent path

Let $H_i=Y_iY_{i+2}-Y_{i+1}^2$ and let $D_i$ be the determinant of
$(Y_{i+r+s})_{0\le r,s\le2}$. Put $d_i=\gcd(Y_i,Y_{i+1})$.
[HankelRank](HankelRank.lean) proves the condensation identity

$$H_iH_{i+2}-H_{i+1}^2=Y_{i+2}D_i.$$

If $D_i$ vanishes on a positive tail, either a zero minor propagates
and the tail becomes geometric, or solving two successive equations
gives fixed real coefficients $Y_{i+2}=aY_{i+1}+bY_i$ on that tail.
For heights escaping to infinity with adjacent ratio tending to one,
division by $Y_i$ gives $a+b=1$. Hence $Y_{i+1}+bY_i$ is constant.
Dividing again forces $b=-1$, so upward jumps are bounded.

[HankelOrbit](HankelOrbit.lean) applies this to the scaled heights
$X_i=G_i u_i$ of a hypothetical rational sum, where $G_i$ is the product
of preceding cancellations. The existing orbit alternative gives
arbitrarily large late upward jumps. Either the reduced heights have
large rises themselves or a large cancellation amplifies a subsequent
rise, which must occur because the reduced heights escape. Hence there
are infinitely many nonzero determinants. Uniqueness of the adjacent
height ratio transfers this conclusion to **every** convergent surviving
seed, independently of its initial scale.

Each row of the integer determinant is divisible by its own $d_j$.
[HankelTarget](HankelTarget.lean) therefore gives, at every nonzero event,

$$|H_iH_{i+2}-H_{i+1}^2|\ge Y_{i+2}d_i d_{i+1}d_{i+2}.$$

The formal separation lemma bounds $|D_i|$ and the displayed inequality
follows by condensation. The divisibility is automatic for exact edges.
It can also be used with an independent upper bound on the minors.

The unrestricted statement is equivalent in Lean to the following.
For arbitrarily large starts $n$ there exists $d$ such that for every
delay $L$, all sufficiently large depths $k$ admit no window satisfying
both conditions below.

* $|A_j/b_j-1|<1/(d+1)$ for $n+L\le j\le n+k$.
* $k\ge3$ and the determinant at $i=n+k-3$ is nonzero with the stated
  separation. The last height used is $Y_{n+k+1}$.

One direction follows by forgetting the terminal condition in the
[existing exclusion test](FiniteTarget.lean). Conversely a convergent
path passes the precision test after some delay and supplies arbitrarily
late nonzero endpoints. No bound on their spacing follows.

## Finite blocks of zeros

[FlatBlock](FlatBlock.lean) now proves a stronger result on exact
seed windows. The following paper proof also covers abstract integer
blocks with the extra endpoint bounds.

Consider a positive integer block $Y_0,\ldots,Y_{L+3}$ with $L\ge1$,
unequal neighbors, and successive ratios in $[7/8,9/8]$. Suppose
$D_0=\cdots=D_{L-1}=0$ and

$$2^L>\max\{Y_1,Y_{L+2},|H_0|,|H_{L+1}|\}.$$

Then the entire block is arithmetic or has period two.

If any interior minor vanishes, condensation propagates zeros throughout
$H_1,\ldots,H_L$ in both directions. Thus $Y_1,\ldots,Y_{L+2}$ are
geometric. For a reduced ratio $p/q$, the endpoints are divisible by
$q^{L+1}$ and $p^{L+1}$ respectively, forcing $p=q=1$, impossible.
This argument leaves the two outer minors free.

Otherwise all minors are nonzero and form a geometric progression.
The same endpoint argument with absolute values forces the ratio
$r=H_1/H_0$ to be $1$ or $-1$. Solve the first two equations and
propagate by the zero determinants to obtain $Y_{j+2}=aY_{j+1}-rY_j$.
The coefficient $a$ is rational. Write it as $p/q$ in lowest terms, $q>0$.
With $V_j=(Y_j,Y_{j+1})^T$ and companion matrix $B$ of rows $(0,1)$ and
$(-r,a)$, we have

$$B^L=[V_L,V_{L+1}][V_0,V_1]^{-1}.$$

Every denominator divides $|H_0|$. For the bottom right entry $z_j$
of $B^j$, $s_j=q^jz_j$ satisfies $s_0=1$, $s_1=p$ and
$s_{j+2}=p s_{j+1}-r q^2s_j$. Hence $s_L\equiv p^L\pmod q$ and
$q^L\mid H_0$. The size bound gives $q=1$. Finally
$a=(Y_2+rY_0)/Y_1$ is in $(1,3)$ for $r=1$ and in $(-1,1)$ for
$r=-1$. The respective integers are 2 and 0, proving the claim.

On a convergent seed the adjacent ratios tend to one by eventual
proportionality to $X$, so $\log Y_i=o(i)$ by summing log ratios.
The size condition therefore holds eventually for any zero block
starting at $n$ with $L\ge\eta n$ for fixed $\eta>0$. Shorter blocks
and repeated exits from the two simple patterns remain possible.

## Exact replay

Run `python3 singleton.py` from this directory under the repository
resource cap. The [census](singleton.py) counts starting triples including
common scalings, using progressions through the split and forced steps
thereafter. The split is 3 for start 4 and 5 for start 5. A recovery
means a nonzero terminal determinant immediately after a zero one.

| Start | Depth | Windows | Nonzero | Recoveries |
|---:|---:|---:|---:|---:|
| 4 | 3 | 715 | 157 | — |
| 4 | 4 | 92 | 15 | 10 |
| 4 | 5 | 29 | 2 | 2 |
| 4 | 6 | 3 | 0 | 0 |
| 4 | 7 | 1 | 0 | 0 |
| 4 | 8 | 0 | 0 | 0 |
| 5 | 5 | 4,429,114 | 352,579 | 199,218 |
| 5 | 8 | 61,750 | 13,873 | 12,832 |
| 5 | 11 | 907 | 5 | 1 |
| 5 | 12 | 210 | 2 | 0 |
| 5 | 13 | 62 | 0 | 0 |
| 5 | 14 | 20 | 0 | 0 |
| 5 | 15 | 7 | 0 | 0 |
| 5 | 16 | 1 | 0 | 0 |
| 5 | 17 | 0 | 0 | 0 |

Never discard an intermediate zero. For start 4 both nonzero endpoints
at depth 5 would be lost. Starting input 72139 produces heights 9 through
17. The next error is $-2$, giving 15 and an input below the band.
Starting input 4141127173 produces heights 29 down to 12. The next
error is $-1$, giving 11 and an input above the band. These exact
failures say nothing uniform about larger starts.

## Related work and remaining question (22 December 2026)

The [upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/302649)
and [bounded visits result](https://github.com/lefttosolve2/open-math-agents/pull/316094)
still leave the divergent normalized LCM case relevant here.
[Walsh's inverse sieve](https://arxiv.org/abs/1105.1551) needs a large set
of points. A single surviving seed provides no such size guarantee.
[Work on dilated Hankel determinants](https://arxiv.org/abs/2607.08279)
uses alternate rows and special sequences. Our consecutive rows permit
condensation without any explicit evaluation formula.

The next question is whether every sufficiently late nonzero event
forces a measurable cost in cancellation or input error. A useful bound
would have to accumulate even for widely spaced events. The row factors
alone do not give that bound, and the long-block classification permits
arithmetic and alternating intervals between events.

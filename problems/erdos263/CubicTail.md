# Cubic tails and primes retained from the origin

**Erdős 263(i) remains open.** Use the [fixed-origin notation](OriginSignal.md).
The classification assumes $\max(0,V_i-V_{i+1})\to0$. The finite
congruences need no slowdown hypothesis. All necessary conditions below
assume a rational sum and the original positive inputs with $A_i/b_i\to1$.

## Lean results

[CubicTail.lean](CubicTail.lean) proves the following alternatives in
`necessary` for one witness $X_i=qZ_i+R_i$ with $R_i\to0$ and $q>0$.
Put $D=\Delta X$, $E=\Delta D$, $h=\Delta E$.

* Eventually $E=e>0$ is constant and $Z_i/i^2\to e/(2q)$.
* Eventually $h=a>0$ is constant and $Z_i/i^3\to a/(6q)$.
* Both $h_i$ and $Z_i/i^3$ tend to positive infinity.

Indeed $C_i=P_i/L_i$ is the product of the preceding
$\gcd(L_j,b_j)$, hence a positive nondecreasing integer. The earlier
[slowdown lemma](OriginCubic.lean) gives eventual monotonicity of the
integers $h_i/C_i$. Outside the quadratic case these are eventually
positive, so $h_i$ itself is nondecreasing. A bounded integer sequence
then stabilizes. For a constant block starting at $m$, `newton` gives

$$6X_{m+k}=6X_m+6D_m k+3E_m k(k-1)+a k(k-1)(k-2).$$

For unbounded $h$, fix any positive integer $B$. After $h_i\ge B$,
choose a later start $s$ with $D_s,E_s\ge0$ by the jump property.
Summation gives $6X_{s+k}\ge Bk(k-1)(k-2)$, hence eventually
$48X_i\ge Bi^3$. The choice of $s$ may depend on $B$.

[CubicPrime.lean](CubicPrime.lean) uses $b_iX_i-X_{i+1}=qP_i$.

* `persist` propagates a zero modulo any divisor of $P_i$ forever.
  `backfill` propagates it back to the start of a constant block if
  the third difference at the hit still belongs to that block.
* `block` takes $p>3$ prime dividing $P_{m+n}$. If the cleared Newton
  cubic has a root modulo $p$ and $p\nmid a$, the number of constant
  third differences starting at $m$ is **less than $n+p$**. Otherwise
  one of the offsets $n,\ldots,n+p-1$ gives a zero, forcing $p\mid a$.
  There is no restriction on the earlier polynomials.
* On an exact positive cubic tail, $C_i\le G_i\le a$ since $G_i\mid h_i$.
  Thus $C$ stabilizes, late inputs are coprime to their prefix LCM,
  and for each fixed modulus greater than one it eventually never
  divides an input. In particular late inputs are units modulo every
  fixed prime power. The starting index depends on the modulus.
* `fresh` uses the support count to obtain arbitrarily large prime
  divisors of prefixes. `noRoot` rules out a rational root $u/v$ by
  choosing such a prime larger than $6+v+a$ and reducing the homogeneous
  equation modulo it. Thus the cubic is irreducible over the rationals.
* `smallPrime` proves that 2 and 3 both divide $a$. Modulo 2 the edge
  equation with odd inputs gives $X_{i+2}=X_i$. Modulo 3,
  $X_{i+3}=X_i+a$. If $a\ne0$ modulo 3, each progression of middle
  heights hits zero within three visits. At a zero the preceding
  input squares to one and the edge forces $E_i=0$. Since $E_{i+3}=E_i$
  this forces every late $E_i=0$, a contradiction.

## Further deductions on paper

The same parity identity gives $2\mid E_i$ late. Together with
$6\mid a$ the Newton formula gives an integral polynomial in the
shifted index. The adjacent gcd $g_i=\gcd(X_i,X_{i+1})$ divides
$X_{i+2}$ by the edge and hence divides $g_{i+1}$ and $h_i$.
On a positive cubic tail it stabilizes at some $g$. Divide all late
heights by $g$ to get $Y$ with coprime neighbors. The edge is homogeneous,
so the parity and mod-three arguments apply again. Thus $Y$ too is an
integral cubic, with leading coefficient $a/(6g)$.

For any late $j$, $g\mid qP_j$ by the origin identity. Each prime
$p\mid b_j$ divides $qP_i/g$ for every $i>j$. A root of $Y$ modulo
$p$ would recur after $j$ and force two adjacent zeros. Therefore
**every prime factor of every sufficiently late input must avoid all
roots of this one primitive polynomial**. This argument also handles
primes dividing the leading coefficient. When the degree stays three,
the reduction is irreducible and its discriminant is a nonzero square
modulo an odd $p$. Indeed Frobenius cycles the three roots, fixing the
Vandermonde product, which after multiplying by the squared leading
coefficient is a square root of the discriminant. The converse fails
for split cubics. This does not force any particular prime into an input.

For primes without a prefix hit, a root $Y(t)=0$ still requires
$Y(t-1)b_{t-1}^2=-Y(t+1)$ by `backward` applied to the original edge
or directly to its divided form. Thus $-Y(t+1)/Y(t-1)$ must be a
square whenever the divisor is invertible. For each candidate $c=b_{t-1}$
the preceding input $u$ must solve

$$Y(t-2)u^2-Y(t-1)u+Y(t)-cY(t-1)=0.$$

For $Y(t)=t^3-12t-7$ at $t=0$ modulo 7 the first test permits
$1,6$ and the second permits neither. The root recurs arbitrarily late.
These are local tests. No assertion about a square in a number field
is needed here.

For a finite interval, even when $p\mid a$, backfill excludes a hit
if any known height in the block is nonzero modulo $p$. At small primes
use the binomial formula directly. A valid period modulo $M$ is
$M\gcd(M,6)$ since its first three positive-order binomial coefficients
are multiples of $M$. Across changes, the product of distinct retained
primes that have already hit divides every subsequent $h_i$. This
gives a cumulative bound by $|h_i|$ at nonzero positions only. It
provides no lower bound on the number of hits.

## Exact experiments

Run `python3 cubic_prime.py` and `python3 -m unittest test_cubic_prime`.
The graph retains $(X,D,E,b)$ modulo $M$, solves the linear congruence
for the next input including all singular solutions, and advances
$E$ by the specified third difference. For prime powers the eventual
unit restriction follows above. Iterative deletion gives states with
arbitrarily long incoming and outgoing runs. An infinite cubic tail
visits each index phase arbitrarily late, so some state with that
phase must survive both tests by finiteness.

* For $t^3+At+B$ with $|A|,|B|\le12$, 522 pairs have no integer
  root (any nonzero root divides $B$ when $B\ne0$). Successive moduli
  2, 3, 4, 5, 7, 8, 9, 11, 13 leave 522, 522, 288, 122, 48, 32, 5,
  1, 0 candidates. This finite family omits other coefficients.
* At a transition from third difference 1 to 2, joining only on
  $(X,D,E)$ leaves 29 triples modulo 5 and 75 modulo 7. Requiring
  the same input leaves 22 and 56 respectively. These counts use
  the unit restriction on both sides. Arbitrary finite intervals
  need the unrestricted edge solver.
* All 21 fixed origins replayed through 100 third differences at
  moduli 2, 3, 4, 5, 7, 8, 9, 25. The 256-edge alternating control
  replayed 255 third differences with one compressed seed. Here the
  last three heights suffice to check an edge, so one more third
  difference is available than in a four-input signal comparison.
* For any finite set of moduli let $M$ be their product. The state
  $(1,0,0,1)$ loops for both $h=6M$ and $12M$ modulo each of them.
  All heights remain units. This modular example illustrates why
  the finite search cannot by itself exclude arbitrary cubics.

The next obstruction needed is a prime forced to occur in an input
and to admit a polynomial root, or an incompatible backward chain
for every remaining cubic. Even a cubic exclusion would leave the
quadratic and supercubic cases and the absence of general slowdown.

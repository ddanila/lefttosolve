# Many deadlines can share one drop

The unrestricted Erdős 263(i) question remains open. This note tests
whether the deadlines in [Locked](Locked.md) can be counted separately.

## An inequality without double counting (Lean)

On any window let $B_i=b_i/A_i$, $D_i=(-\log B_i)_+$ and
$r_i=\log(X_{i+1}/X_i)$, with $t_+=\max(t,0)$.
[DropMass263.account](DropMass.lean) proves

$$
 D_n+\sum_{i=n}^{N-1}(D_i+\mathbf1_{B_i<1}(r_i)_+)
 \le D_N+\sum_{i=n}^{N-1}(-r_i)_+ .
$$

Indeed $B_{i+1}X_{i+1}\le B_i^2X_i$. When $B_i<1$, this gives
$2D_i+r_i\le D_{i+1}$. When $B_i\ge1$, the charge is zero.
Summing gives the claim. An infinite converging path has $D_N\to0$.
This charges each drop once, but convergence permits infinite total
downward variation and the inequality itself follows from the real
recurrence.

## Exact finite examples (Python)

Run `python3 shared_drop.py` for five seeded random trials or
`python3 -m unittest test_shared_drop` for the varying lengths and
corruption checks. For seed 263 with $m=22$, starting at absolute index
160, the verifier checks 56 edges with 22 simultaneous demands and
one descending edge. All heights are pairwise coprime squares. Thus
each transition is clean. Indices below are relative to the start.

For $d=2^{m+13}$ use $e=1/d$, $T=(1-1/d)X_0$ and $k=m+11$.
All starts $0\le i<m$ satisfy

$$ (1+e) B_i^4 X_i^2 \le T X_{i+1},\qquad 7\cdot 2^k e>1. $$

Their [drop theorem](Locked.lean) intervals $[i+2,i+2+k]$ all
contain $m+1$. The first crossing below $T$ occurs there, and every
other edge increases. Each shifted window fits the height cap.

The generator searches for square heights with a modular square root
test and lifts a simple root. The verifier needs no primality assumption.
It checks the initial input residues by forward iteration, then bounds
the actual inputs by directed rounding on the $2^{-256}$ grid. In
particular, the numerical seed is the least CRT solution at or above
the backward target times $A_0$. The CRT period is below $A_0/2^{256}$.
The additive correction in the normalized recurrence has magnitude
below one grid unit, as in [Locked](Locked.md). Every run fixes the
seed once. The seed can vary between lengths.

## Arbitrary fixed length (paper argument)

The following application of Fouvry, Kowalski and Michel (FKM) is a
paper derivation, outside the Lean and numerical checks. The key is to
choose **squares of primes** as heights. A direct application of their
squarefree polynomial result to the next height would fail because the
last modular step is a square.

**Prime selection.** For fixed degree and fixed $0<a<b$, let $P$ be
nonconstant and squarefree over the field of $p$ elements, $p$ a large
prime. There are $\gg p/\log p$ primes $q\in(ap,bp)$ with
$q\equiv1\pmod4$ and $q\bmod p$ in the image of $P$. Constants
may depend on the degree and interval. We explain the progression
restriction since it is additional to FKM Corollary 1.11.

Use [FKM, Proposition 6.7 and Theorem 1.5](https://people.math.ethz.ch/~kowalski/weights-over-primes.pdf)
in the linked preprint. The image indicator outside a bounded set
decomposes into a constant at least $1/\deg P-O(p^{-1/2})$ and
boundedly many trace terms of bounded conductor without exceptional
constituents. The excluded residue classes contribute only $O(1)$
integers here. Expand the progression indicator in four additive
characters. For each frequency $h/4$ take $c$ nearest to $ph/4$.
Twisting a nonexceptional term by $\exp(2\pi i c q/p)$ keeps it
nonexceptional, since the exceptional characters are closed under
additive twists. The rank-one twist adds at most one to each slope at
infinity and leaves finite ramification unchanged, hence preserves
bounded conductor. The residual phase has bounded total variation on
this interval. Partial summation and FKM (1.3) therefore give
$O(p^{1-\epsilon})$ for each nonconstant term. The constant term uses
the prime number theorem in the fixed progression directly. The same
argument works uniformly when the interval lies in a fixed compact
positive range and has length bounded below.

**Selecting the heights.** Fix a finite list of desired height ratios
to a common scale, all in $(0.95,1.05)$. Allow any fixed positive
tolerance small enough to stay in that interval. We can choose distinct
primes $p_j\equiv1\pmod4$ of order $H$ with $X_j=p_j^2$ in the
desired intervals times $H^2$, for sufficiently large $H$. Here are the
extra constraints that guarantee integer inputs. Write $z_0=t$ and

$$ z_{i+1}=z_i(z_i+X_{i+1})/X_i . $$

Choose the first two primes by the prime number theorem in progressions.
When $p=p_j$ is fixed, $j\ge1$, we need
$z_j(t)+X_{j+1}=0\pmod{p^2}$. Modulo $p$, this is
$z_{j-1}(t)^2/X_{j-1}+p_{j+1}^2=0$. Since $p\equiv1\pmod4$,
choose the next prime in the image of
$P(t)=\sqrt{-1}\,z_{j-1}(t)/p_{j-1}$ modulo $p$.
Exclude critical values, costing only boundedly many candidates.
The root of the squared equation is simple because $p_{j+1}\ne p$.
It lifts modulo $p^2$ by Hensel's lemma.

To ensure squarefreeness at each step, when choosing $p_j$ exclude primes
dividing the leading coefficient, denominators or discriminant of
$z_{j-1}$ after clearing denominators. This polynomial uses only earlier
heights. For fixed length these integers have size $H^{O(1)}$, so only
boundedly many primes of order $H$ are lost. The discriminant is nonzero
over the rationals. A critical point first hits the vertex of some
quadratic, whose output is $-X_{i+1}^2/(4X_i)$, strictly between
$-0.3H^2$ and zero. Subsequent quadratics preserve that interval
(the magnitude is at most $0.3(1.05-0.3)H^2/0.95$) and never hit zero.
Thus zero is a regular value. For the linear initial polynomial no
critical values arise.

Each lifted $t$ prescribes $b_0=(t+X_1)/X_0$ modulo $X_j$.
CRT combines these conditions. Inductively, $z_i=b_iX_i-X_{i+1}$
and $z_{i+1}=b_i z_i$, with the next division exact by its own
congruence since earlier divisors are units there. With the heights
fixed, take the starting index sufficiently late. The initial normalized
input can then approximate any prescribed positive target. At each
fixed step the actual normalized inputs approach the real recurrence
$B_{i+1}=B_i^2 X_i/X_{i+1}$, since the additive errors vanish.

**Sharing the drop.** For any fixed $m\ge1$ use $2m+12$ edges.
First take ideal heights 1 through index $m$, then $1-2^{-10}$
thereafter. Set $B_{m+1}=1$ and solve the real recurrence backwards,
keeping $B_i=1$ thereafter. For $i<m$ one has
$B_i^4=(1-2^{-10})^{4/2^{m+1-i}}\le1-2^{-m-9}$
by concavity. Thus the deadline inequalities above hold strictly with
the specified $d$, and the bands have slack. Perturb each plateau into
a strictly increasing sequence while preserving all strict conditions.
Apply the prime selection and CRT argument with sufficiently small
tolerance. This yields arbitrarily many deadlines sharing one drop,
even with exact integer edges. No quantitative dependence of $H$ on
$m$ or common origin for different lengths is obtained.

## Consequence for the search

An approach requiring bounded multiplicity per descending edge cannot
follow from local window conditions alone. The examples also have no
local cancellation cost. The next distinction to exploit is the
availability of a *long preceding history from the same rational tail*
at a scale growing with the length. The prime construction makes
no guarantee of such a history.

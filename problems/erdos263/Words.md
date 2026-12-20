# Erdős 263(i) — forcing runs by excluding short sequences of rises

**Status.** This is a mathematical argument with a finite computation.
The larger-cap extension has not been checked in Lean. The local
merger theorem it uses, the existence of suitable primes, and the
separate three-unit argument are [formalized](Merger.lean).
The unrestricted conjecture remains open. No priority claim is made.

Use the [reduced orbit](Fixed.md) of a putative rational counterexample.
In particular $u_i\to\infty$, $r_i=g_i u_{i+1}/u_i\to1$ and adjacent
numerators are coprime. A clean step has $g_i=1$.

## Result and quantifiers

Fix integers $1\le J\le2600$ and $R\ge1$. There are constants
$C=C(J,R)$ and $N$ (the latter may depend on the orbit) such that
every interval $[m,n]$ with

$$
 m\ge N,\quad u_n-u_m\ge C,\quad
 u_{i+1}\le u_i+J\quad(m\le i<n)
$$

contains $R$ consecutive clean rises of one constant size
$d\in[1,J]$. The size need not be the same on different intervals.
There is no bound here on the time needed to gain $C$ in height.

For every fixed $J$, including $J>2600$, the same argument before
the finite computation forces arbitrarily many consecutive clean
positive rises in a single square class. The finite computation
upgrades a common square class to equality for the stated range.

## Creating a finite interval of controlled heights

Take $H=J(R+7)$. We will prescribe a residue of a threshold $T$,
using finitely many distinct primes and CRT. Let $P$ be their product.
Set $C=P+H$ and choose $u_m\le T<u_m+P$ in that class. Then
$u_n>T+H$. At the last index $i\in[m,n]$ with $u_i\le T$,
the crossing rise is positive, at most $J$, and clean since
$r_i<4/3$ eventually. Its endpoint lies between $T+1$ and $T+J$.

Until first exceeding $T+H$ after that crossing, every step from
$y\in[T+1,T+H]$ is also clean. Its endpoint exceeds $T$ and
$g<(4/3)(T+H)/T<2$ once $T>2H$. We can impose this uniformly by
taking $N$ sufficiently large. No such step has zero increment since
adjacent numerators are coprime and large.

At any such $y$, let $d$ be the incoming positive rise and $e$ the
next signed increment. By [the clean jump identity](Jump.lean),

$$
 e\equiv b_{\rm prev}^2 d\pmod y.
$$

For each offset $h=1,\ldots,H$ and each $1\le d\le J$,
$-H\le e\le J$ with $de$ a nonzero nonsquare integer, choose
a fresh odd prime at which $de$ is a nonsquare. Infinitely many exist
by quadratic reciprocity and Dirichlet, or by Chebotarev in the
quadratic field. Prescribe $T+h=0$ modulo that prime. If the pair
occurred at $y=T+h$, multiplying the congruence by $d$ would make
$de$ a square, a contradiction. Induction now forces positive rises
with a common squarefree part $f$. There are at least $R+7$ rises
available, by the upper bound $J$ on each rise.

## A modular test for a change of rise

A word $(d_1,\ldots,d_s)$ lists consecutive clean rises. At the
height immediately before the last rise impose $y=0$ modulo a test
prime. The state $v$ there must equal $-d_s$ since $b y=v+d_s+y$.
Work backwards with $t=0$ initially. For each earlier rise $d$ in
reverse order, the previous height is $u=t-d$. If $u$ is a unit,
the map of denominators from that height to $t$ is

$$
 F_{u,t}(v)=v(v+t)/u.
$$

Replace the target set by all preimages under this quadratic, and
replace $t$ by $u$. An empty set excludes the word. Dividing every
rise by their gcd has no effect after scaling both heights and
denominators over a field where that gcd is invertible. We use
normalized words to search and avoid primes dividing the scaling
factor when assigning fresh primes.

### Why a finite witness yields arbitrarily many primes

Consider the composition over the rationals with endpoint height
zero and subtract its required terminal value. The witness prime
avoids every denominator $u$ and the leading coefficient is a unit.
Thus all roots are integral at that prime. In the splitting field
choose a prime above it. A lift of residue-field Frobenius to the
decomposition group fixes no root. A fixed root would reduce to a
root in the prime field, contrary to the test. By the
[Chebotarev density theorem](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf),
infinitely many unramified primes have this same Frobenius conjugacy
class. Outside the finite set where distinct roots coalesce or
coefficients fail to reduce with full degree, the polynomial still
has no root in the prime field at those primes.

The search also conservatively rejects witnesses with a new critical
collision. At each quadratic it compares the forward image of the
critical point $-t/2$ with the final target, modulo the prime and
over the rationals. A collision already present over the rationals
is permitted. The Frobenius argument above needs only rootlessness
and the unit conditions at the witness prime.

## The finite computation

Since $d_i=f a_i^2$ and $51^2=2601$, it suffices to search the
alphabet $1^2,\ldots,50^2$. Start with all 2,500 pairs. Append
each possible step to every surviving prefix. Always keep an
unchanged last step. For a change, try each suffix of length at
least three, removing the word if any suffix has a witness among
the primes from 5 through 500. Failure to find a witness only
retains a candidate.

| Length | Retained | Rejected at this stage | Retained ending in a change |
|---|---:|---:|---:|
| 3 | 3,309 | 121,691 | 809 |
| 4 | 3,387 | 162,063 | 78 |
| 5 | 3,392 | 165,958 | 5 |
| 6 | 3,392 | 166,208 | 0 |

For each excluded suffix used in the search and each offset $h$
in the controlled interval, assign a fresh rootless prime greater
than $J$ and require $T+h=0$ modulo that prime. These are additional
congruences in the same CRT as above. Every actual six-rise window
whose intermediate heights stay inside the interval therefore
ends with two equal rises. Sliding the window gives the required
constant run. The crossing itself may serve as the first rise,
since only the heights immediately before the last rise of each
tested suffix need prescribed congruences.

[The search](words.py) constructs preimages by square roots.
[The cross-check](test_words.py) rebuilds the surviving prefixes
and verifies 107,014 distinct normalized witnesses by propagating
all initial residues forward. Run both from this directory.

```sh
python3 words.py
python3 test_words.py
```

## From local gain to a global alternative

Fix a nonempty finite set of [good primes](Mergers.md) for length
$L\ge1$, each larger than $J$, and take $Q$ to be their product
raised to any positive power. Use $R=Q+L+2$. Since $d$ is coprime
to $Q$, some height $u_j$ in the constant run is divisible by $Q$
with at least $L+1$ preceding steps and one outgoing step in the run.
[Merger263.joint](Merger.lean) gives $Q\mid b_{j-k}-1$ for
$1\le k\le L$. Thus the bound on required gain applies to these
input blocks as well.

Suppose this fixed block eventually never occurs. Every sufficiently
late interval of steps with increases at most $J$ has net gain below
$C$. Let $i$ range over the remaining steps with rise
$D_i=u_{i+1}-u_i>J$. Then

$$
 \sum_{i:D_i>J} D_i/u_i=\infty.
$$

Indeed there must be infinitely many such steps by escape. At
successive indices $i<i'$ we have $u_{i'}\le u_i+D_i+C$.
Taking logarithms and using $D_i\ge1$ bounds the log gain above by
$(1+C)D_i/u_i$. The telescoped log gain is unbounded.

This conclusion allows unrestricted jumps. It still leaves two
possibilities, repeated congruence blocks or divergent relative
growth on large jumps. The CRT period can be enormous, and the
argument does not show that either alternative is impossible.

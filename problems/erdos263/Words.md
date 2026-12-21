# Erdős 263(i) — forcing runs by excluding short sequences of rises

**Status.** This is a mathematical argument with a finite computation.
[Corridor.lean](Corridor.lean) proves the arbitrary-cap square-class step.
[WordTest.lean](WordTest.lean) verifies the local test and its use given
arbitrarily large witnesses. The full search and the Chebotarev argument
are outside Lean. The local
merger theorem it uses, the existence of suitable primes, and the
separate three-unit argument are [formalized](Merger.lean).
The unrestricted conjecture remains open. No priority claim is made.

Use the [reduced orbit](Fixed.md) of a putative rational counterexample.
In particular $u_i\to\infty$, $r_i=g_i u_{i+1}/u_i\to1$ and adjacent
numerators are coprime. A clean step has $g_i=1$.

## Result and quantifiers

Fix integers $1\le J\le251000$ and $R\ge1$. There are constants
$C=C(J,R)$ and $N$ (the latter may depend on the orbit) such that
every interval $[m,n]$ with

$$
 m\ge N,\quad u_n-u_m\ge C,\quad
 u_{i+1}\le u_i+J\quad(m\le i<n)
$$

contains $R$ consecutive clean rises of one constant size
$d\in[1,J]$. The size need not be the same on different intervals.
There is no bound here on the time needed to gain $C$ in height.

For every fixed $J$, including $J>251000$, the same argument before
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

The original Python search also conservatively rejects witnesses with a new critical
collision. At each quadratic it compares the forward image of the
critical point $-t/2$ with the final target, modulo the prime and
over the rationals. A collision already present over the rationals
is permitted. The Frobenius argument above needs only rootlessness
and the unit conditions at the witness prime.

## The finite computation

Since $d_i=f a_i^2$ and $501^2=251001$, it suffices to search the
alphabet $1^2,\ldots,500^2$. Start with all 250,000 pairs. Append
each possible step to every surviving prefix. Always keep an
unchanged last step. For a change, try each suffix of length at
least three, removing the word if any suffix has a witness among
the primes from 5 through 500. Failure to find a witness only
retains a candidate.

| Alphabet size | Length | Retained | Rejected at this stage | Retained ending in a change | Largest prime used |
|---:|---:|---:|---:|---:|---:|
| 50 | 3 | 3,309 | 121,691 | 809 | 199 |
| 50 | 4 | 3,387 | 162,063 | 78 | 311 |
| 50 | 5 | 3,392 | 165,958 | 5 | 293 |
| 50 | 6 | 3,392 | 166,208 | 0 | 179 |
| 100 | 3 | 12,592 | 987,408 | 2,592 | 241 |
| 100 | 4 | 12,806 | 1,246,394 | 214 | 431 |
| 100 | 5 | 12,821 | 1,267,779 | 15 | 293 |
| 100 | 6 | 12,821 | 1,269,279 | 0 | 197 |
| 200 | 3 | 47,818 | 7,952,182 | 7,818 | 281 |
| 200 | 4 | 48,364 | 9,515,236 | 546 | 467 |
| 200 | 5 | 48,407 | 9,624,393 | 43 | 457 |
| 200 | 6 | 48,407 | 9,632,993 | 0 | 227 |
| 250 | 3 | 73,516 | 15,551,484 | 11,016 | 313 |
| 250 | 4 | 74,242 | 18,304,758 | 726 | 491 |
| 250 | 5 | 74,300 | 18,486,200 | 58 | 467 |
| 250 | 6 | 74,301 | 18,500,699 | 1 | 307 |
| 250 | 7 | 74,301 | 18,500,949 | 0 | 239 |
| 300 | 3 | 104,719 | 26,895,281 | 14,719 | 313 |
| 300 | 4 | 105,664 | 31,310,036 | 945 | 491 |
| 300 | 5 | 105,744 | 31,593,456 | 80 | 467 |
| 300 | 6 | 105,745 | 31,617,455 | 1 | 379 |
| 300 | 7 | 105,745 | 31,617,755 | 0 | 239 |
| 400 | 3 | 182,990 | 63,817,010 | 22,990 | 313 |
| 400 | 4 | 184,389 | 73,011,611 | 1,399 | 499 |
| 400 | 5 | 184,506 | 73,571,094 | 117 | 479 |
| 400 | 6 | 184,507 | 73,617,893 | 1 | 487 |
| 400 | 7 | 184,507 | 73,618,293 | 0 | 311 |
| 500 | 3 | 282,226 | 124,717,774 | 32,226 | 379 |
| 500 | 4 | 284,064 | 140,828,936 | 1,838 | 499 |
| 500 | 5 | 284,219 | 141,747,781 | 155 | 479 |
| 500 | 6 | 284,221 | 141,825,279 | 2 | 487 |
| 500 | 7 | 284,221 | 141,826,279 | 0 | 311 |

For each excluded suffix used in the search and each offset $h$
in the controlled interval, assign a fresh rootless prime greater
than $J$ and require $T+h=0$ modulo that prime. These are additional
congruences in the same CRT as above. Every actual seven-rise window
whose intermediate heights stay inside the interval therefore
ends with two equal rises. Sliding the window gives the required
constant run. The crossing itself may serve as the first rise,
since only the heights immediately before the last rise of each
tested suffix need prescribed congruences.

[The original search up to size 50](words.py) constructs preimages by square roots.
[The cross-check](test_words.py) rebuilds the surviving prefixes
and verifies 107,014 distinct normalized witnesses by propagating
all initial residues forward. Run both from this directory.

```sh
python3 words.py
python3 test_words.py
```

[WordScan.cpp](WordScan.cpp) checks every rejection again by forward
evaluation over the entire prime field. It uses the unit and rootlessness
conditions above. The search enumerates the extensions of all surviving
prefixes, so an excluded shorter prefix need never be extended. The
reported counts include repeated normalized suffixes. For sizes above 10, stderr records the surviving words ending in a change. The small run
emits the length, zero-based suffix start, prime and full word on stderr.
[An independent test](test_wordscan.py) reconstructs that tree, divides
each suffix by its gcd and checks every certificate.

```sh
g++ -std=c++17 -Wall -Wextra -O3 WordScan.cpp -o /tmp/wordscan
for size in 50 100 200 250 300 400 500; do
  /tmp/wordscan "$size" 500 2>"/tmp/live-$size" || exit 1
done
python3 overlap.py </tmp/live-500
python3 -m unittest test_wordscan
```

The formal checker takes a prefix list and a final rise. For example
`check 7 [1,1] 4` excludes $(1,1,4)$ at an endpoint divisible by 7,
including scalings by any factor prime to 7. A vanishing denominator
always makes the checker decline that certificate. The supply theorem
uses a separate hypothesis of arbitrarily large successful primes.
The finite computations alone establish no such hypothesis in Lean.

[Overlapping tests](Overlap.md) gives the Lean compactness argument,
the surviving exceptional words and the remaining all-cap question.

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

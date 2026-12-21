# Erdős 263(i) — overlapping windows and the all-cap question

The [seven-rise calculation](Words.md) reaches $J=251000$. The subsequent
[cycle argument](Cycles.md) extends the computational bound to $J=1002000$. The arguments
below isolate what an obstruction at larger caps would have to do.
They do not settle the unrestricted problem.

## The exact reduction

[Overlap.lean](Overlap.lean) reads rises backwards. At offset $a$ the
terminal rise is $w_a$. The preceding $k$ rises are passed to the checker
in chronological order $w_{a+k},\ldots,w_{a+1}$. A window is excluded
if the checker succeeds for arbitrarily large primes. This quantifier
is essential for placing simultaneous congruences by CRT.

A live prefix through index $N$ has entries in $[1,J]$, square products
of neighbors, no excluded window anywhere, and no constant block of
$R+1$ entries. If such prefixes exist for every $N$, sequential compactness
of the product of finite alphabets gives a single infinite live sequence.
Every fixed finite prefix of the limit eventually agrees with a sampled
prefix, including all its overlapping tests.

Conversely, if no infinite live sequence exists, finitely many windows
suffice. The proof places their exclusions at every controlled height
by [Corridor263.corridor](Corridor.lean). One extra crossing step ensures
that the initial height of even the oldest rise tested is controlled.
A sufficiently large net gain under the cap then forces a constant block.

**Open implication.** Show that every infinite live sequence has some
offset admitting an infinite integer path as in [Ancestors.md](Ancestors.md),
or exclude such sequences directly. The integer path would contradict
liveness by stabilization. The hypothesis of `Overlap263.universal`
is therefore equivalent to excluding infinite live sequences. The lemma
does not by itself establish the hypothesis.

## An all-cap exclusion

For chronological rises $(a,b,c)$ with $t^2=bc$, the terminal value is
$-c$. Its two predecessors at height $-b$ are $\pm t$. The discriminants
one step further back are
$$
 D=b^2+4(a+b)t,\qquad -E=b^2-4(a+b)t.
$$
When $E>0$ and $D$ is a nonsquare, arbitrarily large primes make both
discriminants nonsquares. Choose a large prime $q$ making $D$ a nonsquare.
If $-E$ is a square there, take a prime $p\equiv-q\pmod{8DE}$ by
Dirichlet. Quadratic reciprocity preserves the characters of $D,E$ and
reverses that of $-1$. The formal proof in [Reflection.lean](Reflection.lean)
uses this direct construction without a general Chebotarev theorem.

In particular, take $(a,4d,d)$ with $ad=r^2$ and $d>0$. Here $E>0$ and
$D=48d^2+8r^2$. If this were $x^2$, reduction modulo 3 forces $3\mid r,x$.
Reduction modulo 9 then forces $3\mid d$. Dividing all three by 3
contradicts descent. Hence **no infinite live sequence contains a
fourfold drop**, regardless of the jump cap.

A further necessary condition on paper follows by writing the rises
as $f(A^2,B^2,C^2)$ with $B<4C$. Survival requires
$X^2=B^4+4BC(A^2+B^2)$, hence
$$
 X^2+(AB)^2=B(B+4C)(A^2+B^2).
$$
Dividing the two norms in the Gaussian rationals shows that $B(B+4C)$
must be a sum of two rational squares. This filter depends only on the
last two rises. It leaves many possibilities, including $B=C$.

## A fully formalized range

For $J\le15$, the Lean kernel checks that every allowed triple with
$a,b,c>0$, $ab,bc$ squares and $b>c$ satisfies the two discriminant
conditions above. Hence every infinite live sequence would be nonincreasing
in reverse chronological order. Once it hits its minimum it stays
constant, contradicting liveness. Together `Reflection263.fifteen` and
`Overlap263.constantRuns` give the constant-run implication in this
range with no external certificates. At $J=16$ the triple $(4,16,1)$
has $D=576$, so extending that particular table requires more information.

## What the overlap detects

At size 500 the only normalized retained change at length six is
$(4,1,1,1,1,53361)$. Starting with $-53361$, an integer path continues
through $-231,-21,-7,-4,-4$. More fours on the left preserve $-4$
indefinitely. No test confined to the final endpoint can exclude this
extension. The earlier triple $(4,4,1)$ already fails modulo 17.
The fourfold-drop theorem covers any preceding rise in the same class.

[The audit](overlap.py) uses the changing survivors from WordScan,
including prefixes that have already passed earlier tests. It removes
common scale and enumerates exact integer ancestors. At every first
nonsquare discriminant along a branch it records that discriminant
and stops that branch. If no branch survives, simultaneous nonsquares
at those first failures suffice to kill every modular path outside
finitely many bad primes. The criterion for this simultaneous choice
is absence of an odd subset multiplying to a square, by
[Filaseta and Richman (1989)](https://portal.mardi4nfdi.de/wiki/Sets_which_contain_a_quadratic_residue_modulo_%5C%28p%5C%29_for_almost_all_%5C%28p%5C%29).
An odd relation only blocks this sufficient test. Deeper modular
branches may still fail.

| Length | Integer path | No path, no odd relation | No path, odd relation |
|---|---:|---:|---:|
| 3 | 13,459 | 0 | 0 |
| 4 | 488 | 27 | 1 |
| 5 | 53 | 1 | 0 |
| 6 | 1 | 0 | 0 |
| 7 | 0 | 0 | 0 |

All 28 cases in the middle column have explicit witnesses from 503
through 857. The last column contains precisely the [known
counterexample](Ancestors.md). These counts concern the sampled
alphabet and search procedure only.

## Additional residue tests

For a periodic chronological word the audit propagates all nonzero
pairs $(u,v)$ modulo each prime. It retains all transitions allowed by
$bu=v+u'$ and $v'=bv$, including singular $u=0$ and $b=0$.
A whole period maps the full state set into a subset. Monotonicity
makes its iterates decreasing, so stabilization detects any possible
cycle. Separate primes can be combined by CRT since the allowed states
and transitions are coordinatewise. Empty state sets at 2, 3 and 11
respectively rule out indefinite clean repetition of $(1,4)$, $(1,9)$
and $(16384,16384,16384,1089)$. These tests use actual step sizes.
Scaling by a multiple of the test prime can change the answer.
Aperiodic sequences are outside this calculation.

## Unrestricted alternative

[JumpMass263.alternative](JumpMass.lean) fixes $J$, a finite set of
good primes larger than $J$, a length $L$ and a positive exponent.
Write $Q$ for the resulting prime-power product. Any orbit satisfies
at least one of the following.

1. An infinite live word avoids constant runs of length $L+Q+2$.
2. Arbitrarily late endpoints satisfy $Q\mid u_j$ and
   $Q\mid b_{j-k}-1$ for every $1\le k\le L$.
3. The relative gains on jumps above $J$ have divergent sum.

The first alternative is eliminated in the computed range using
the argument in Words.md, which still uses Chebotarev on paper.
For $J\le15$, `Reflection263.smallAlternative` eliminates the first
alternative entirely in Lean. The other two alternatives are open. The proof of divergence charges
each intervening capped interval at most a fixed additive gain in
height, then bounds log growth by a constant times the jump sum.
This constant depends on the chosen finite CRT conditions. Letting
$J$ vary with the index would require new uniform estimates.

## Related work checked on 21 December 2026

The [merged bounded-visits proof](https://github.com/lefttosolve2/open-math-agents/pull/316094)
applies a lemma already present in the reduction file. The [dyadic floor result](https://itsdavis.com/solved-conjectures/results/erdos-263-dyadic/formalization/)
fixes the input perturbation to a particular family.
[Cook's work on problem 243](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos-243-reciprocal-tail-rigidity.tex)
is relevant to the quadratic transition. I found no argument in these
sources establishing an integer lift for arbitrary overlapping windows.
Results about iteration of a single polynomial need particular care
here because the quadratic changes with every height.

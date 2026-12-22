# Erdős 263(i) — consecutive errors and the next input

The unrestricted question remains open. For positive inputs with
$A_i/b_i\to1$, where $A_i=2^{2^i}$, a rational sum forces each
sufficiently late $b_{i+1}-1$ into a set of at most
$2\lfloor D_i/b_i\rfloor^2$ residue classes modulo $D_i$. This set
uses only the inputs through $b_i$. Its proportion tends to zero.
Even when this test always succeeds, the compatible signed errors can
still prove irrationality.

## Exact identities

Write $P_i/D_i$ for the reduced sum strictly before $i$, starting at
$0/1$. The cancellation when adding the next fraction is

$$
 k_i=\gcd(b_iP_i+D_i,b_iD_i),\qquad
 k_i(P_{i+1},D_{i+1})=(b_iP_i+D_i,b_iD_i).
$$

Suppose the total is reduced to $a/q$. The [denominator test](Normalization.md)
gives $J_i=\lfloor qD_i/b_i\rfloor+1=aD_i-qP_i$ eventually. Define
$E_i=(b_i-1)J_i-qD_i$ and $\delta_i=b_i^2-b_i+1-b_{i+1}$. Then

$$
 k_iJ_{i+1}=b_iJ_i-qD_i=J_i+E_i,\qquad
 b_i^2E_i=\delta_i k_i J_{i+1}+k_iE_{i+1}.
$$

[ErrorPair.lean](ErrorPair.lean) proves these identities and
$E_i=(\mathrm{rate}_i-1)J_i$, with rate tending to one.
The errors are eventually nonzero since a zero would make the
reduced tail numerator divide its denominator while that numerator
tends to infinity. Also $J_i\sim qD_i/b_i$ and
$k_iJ_{i+1}/J_i\to1$. Therefore both coordinates of

$$
 (x,y)=(E_i,k_i E_{i+1})
 \in \mathbb Z(b_i-1,b_i(b_{i+1}-1))+D_i\mathbb Z^2
$$

are $o(D_i/b_i)$. The multiplier in this lattice is $J_i$.
No bound on $k_i$ is needed. In particular, if for some fixed
positive $K$ infinitely many indices have no vector with **both**
coordinates nonzero and $K b_i\max(|x|,|y|)<D_i$, the sum is
irrational. The same holds for arbitrarily late finite windows
admitting no common error sequence, even with varying lengths.

## Counting possible next inputs

[PairSieve.lean](PairSieve.lean) uses $d=D_i$, $b=b_i$ and
$B=\lfloor d/b\rfloor$. For any integer $a$, at most $B$ residues
$n$ modulo $d$ satisfy $an\equiv x$ for some $1\le x\le B$.
Indeed $g=\gcd(a,d)$ divides $x$ and each such multiple has $g$
preimages. The Lean proof assigns a distinct integer in $[0,B)$ to
each preimage using its least positive representative minus one
minus $\lfloor gn/d\rfloor$, taking $0\le n<d$.

Orient a nonzero pair so $x>0$. There are at most $B$ choices of
$t$ modulo $d$ with $(b-1)t\equiv x$. For each choice apply the same
bound with multiplier $bt$ or $-bt$ to the positive magnitude of $y$.
This leaves at most $2B^2$ possibilities for $b_{i+1}-1$ modulo $d$.
The count covers composite moduli and nonunits. The exclusion of
both axes is essential.

For any admissible inputs, $D_{i+1}\le b_iD_i$ and eventually
$b_i\le2A_i$, so $D_i\le C2^i A_i$. Consequently
$B^2/D_i\le D_i/b_i^2\to0$. This also forces any two vectors in the
box to be collinear eventually. Their determinant is a multiple of
$D_i$ with magnitude at most $2B^2$. The assertion is about residue
classes for a given prefix. It gives no independence between steps.

## Using the sign and the overlap

[PairRise.lean](PairRise.lean) proves that arbitrarily late indices
must allow $x>0$ and $x+y>0$ simultaneously. In fact $J_i\to\infty$,
so there must be infinitely many $i$ with both following values
strictly larger. Otherwise one could move forward forever by steps
of length one or two without increasing the value. At these indices
$x+y=k_i k_{i+1}J_{i+2}-J_i>0$.

For example, any common divisor $M$ of $D_i$ and $b_i b_{i+1}-1$
divides $x+y$. If eventually one can always choose such an $M$
with $D_i\le K M b_i$ for fixed $K$, the box with constant $2K$
cannot have a positive sum. This proves irrationality.

[PairDrift.lean](PairDrift.lean) gives a longer test. Let $f_i$ be
any integer sequence with $(f_i,k_i f_{i+1})$ eventually in these
lattices, both coordinates nonzero and strictly smaller in magnitude
than $D_i/b_i$. If its partial sums revisit one integer infinitely
often, the series is irrational. Indeed collinearity and the common
middle coordinate force a single nonzero proportionality factor
between $f$ and $E$ on a whole tail. But

$$
 \sum_{i=m}^{n-1} E_i \ge J_n-J_m \longrightarrow +\infty
$$

for fixed sufficiently large $m$. No periodicity assumption is needed.

## Why long windows can still pass

Here is a paper construction of genuine infinite inputs passing all
the local boxes, including overlapping ones. Take either periodic
word $f=(1,-1)$ or $f=(1,1,-1,-1)$. Choose pairwise coprime inputs
coprime to 6, with $\gcd(b_i-1,D_i)=1$ and

$$
 b_{i+1}\equiv1+f_if_{i+1}(1-b_i^{-1})\pmod {D_i}.
$$

Then $D_i$ is the product of earlier inputs and $k_i=1$.
Taking $t=f_i/(b_i-1)$ modulo $D_i$ gives the pair
$(f_i,f_{i+1})$. The second word permits simultaneous positive gains
infinitely often. Both words return to zero every period, so the
signed sum test applies.

For existence, start with ones up to a sufficiently large index.
Choose each later $b_j$ within $A_j/j^2$ of $(1+1/j)A_j$.
For primes in $D_{j-1}$ the displayed congruence fixes $b_j$.
For each prime $p$ newly introduced by $b_{j-1}$ require $b_j-1$
and every
$f_j+s(b_j-1)$ to be nonzero modulo $p$, where $s$ ranges over
the partial sums of one period beginning at $j$, including zero.
The choice $s=f_j$ also excludes $b_j=0$. These conditions exclude
at most three residues since each word has at most three distinct
partial sums at any phase. They ensure all future inverses exist.
Indeed $t_j=f_j/(b_j-1)$ then evolves by $t_{j+1}=t_j+f_j$ modulo
$p$, returning after one period. Both $t_j$ and $t_{j+1}$ are units,
so $b_j=t_{j+1}/t_j$ and $b_j-1$ are units.

To see that there is room, enforce coprimality to 6 by the progression
$b_j\equiv1\pmod6$. The resulting progression has step $6D_{j-1}$
before sieving the new primes. There are at least
$A_j^{1/2-o(1)}$ available terms by the product bound above.
For $w$ distinct new primes, inclusion-exclusion leaves at least
$L(2/5)^w-4^w$ terms out of $L$ consecutive progression terms.
Here $p\ge5$ and $w!\le b_{j-1}$ implies $w=o(\log A_j)$ uniformly.
Thus the choices exist. Multiplying the relative factors gives
$D_i/b_i\sim c i$ for some $c>0$, so these are examples in the
large-LCM branch outside the centered gcd criterion. The construction
is on paper. Lean proves the criteria used to analyze it.

## Exact computations

[error_pair.py](error_pair.py) computes a triangular basis, optionally
intersecting with $k_i\mid y$. It reduces that basis in the Euclidean
norm, then checks the finitely many contenders in the maximum norm.
For a reduced basis $u,v$ with $u$ shorter, the squared perpendicular
component of $v$ is at least $3\|u\|_2^2/4$. Any contender has squared
length at most $2\|u\|_2^2$, so up to sign only $u,v,v+u,v-u$ matter.

When twice the squared radius is below the determinant of the
intersected lattice, all surviving pairs lie on one line. The shortest
vector generates the lattice on that line. A coordinate axis rules
out the edge. For consecutive shortest vectors $(r_i,s_i)$ their
multipliers satisfy $t_i s_i=k_i t_{i+1}r_{i+1}$. Starting with
$t_0=1$, propagate rational ratios and clear denominators by their
LCM. This gives the least integral chain up to sign. Wider boxes
are marked undecided.

For $\delta_i\ne0$ the direction alone recovers the only possible
total. Set $z=(b_i^2-\delta_i)x-y$. Then
$z=\delta_i J_i$ for the true errors, and the total is
$P_i/D_i+z/((b_i-1)z-\delta_i x)$. Reject a zero denominator.
When $\delta_i=0$ only $y=b_i^2 x$ follows from the recurrence.

[Finite tests](test_error_pair.py) compare the shortest-vector routine
against direct enumeration through modulus 12 and the residue sets
against all multipliers through modulus 16. The periodic examples
start with the actual empty prefix and check ten steps for each word.

The [positive grid](Reduced.md) gives a different stress test. Take
a clean path $u\mapsto u+1$ with $v\mapsto bv$ and
$(b-1)u-v=1$. At each step prescribe the prefix to be $a/q-u/v$.
These fractions update by adding $1/b$. Writing the prefix in lowest
terms gives $J=hu$ and $E=h$ when the rounding succeeds, where
$h=qD/v$. Then $kE'=E$ and every direction is $(1,1)$.
Windows of lengths 3, 5 and 8 pass the overlap and continued fraction
checks for the same fixed total $1/5$. They also work with total 1.
Increasing just the following input by one in the first control
destroys the small pair while preserving the original denominator
pass and centered gcd.

These are restarted prefixes. For example, the total 1 control
cannot generally come from the requisite number of earlier terms.
[Soundararajan's proof of the Egyptian fraction bound](https://arxiv.org/abs/math/0502247)
bounds every sum of $n$ unit fractions below 1 by the corresponding
Sylvester sum. Its deficit is larger than $1/A_n$ by an unbounded
factor. Indeed with $d_1=2$ and $d_{n+1}=d_n(d_n+1)$ the deficit is
$1/d_n$ and $d_n+1\le3^{2^{n-1}}$. This argument for total 1 gives
no uniform bound for all reduced totals.

The remaining case requires a chain coming from one genuine prefix
history. A rational total would force the signed cumulative errors to
escape, while every late direction with nonzero gap must reconstruct
that same total. Sparsity of local choices alone leaves this possible.

[Koizumi's Theorem 4](https://math.colgate.edu/~integers/aa28/aa28.pdf)
leaves a countable exceptional set of bases. That result does not
exclude the particular base 2. The present counting argument fixes
the base and varies the next input instead.

## Replay results

Run `python3 error_pair.py` here for both scans and
`python3 -m unittest test_error_pair` for the individual controls.
See [Mass.md](Mass.md) for the full regression commands.

The [normalization census](Normalization.md) gives 31,922 restarted
windows and 60,711 suffix starts. All six surviving alternative scales
were replayed. Each occurs at the last observation, so none supplies
a second input for a pair test. Among the 28,789 original adjacent
pairs the trial denominator recovered the seed numerator twice in
2,705 cases. Use the strict radius $B=\lfloor(D_i-1)/b_i\rfloor$
for these finite comparisons, with no claim of an asymptotic cutoff.

| Filter | Pairs remaining |
| --- | ---: |
| Centered gcd at most B | 124 |
| Also a shortest nonzero vector of height at most B, allowing axes | 20 |
| Both coordinates nonzero | 16 |
| Also requiring cancellation to divide the second coordinate | 16 |
| Also recovering the seed numerator twice | 0 |

The exact residue enumeration and the intersected lattice computation
gave the same 16 survivors in this sample. Most observations are too
early to meet even the size requirement. These rates cannot estimate
the chances of a rational infinite path.

A separate scan starts at $1/D$ for $5\le b\le25$,
$b<D<\lfloor b^2/2\rfloor$, with two successive gaps independently
in $[-4,4]$. Of 412 cases passing both local tests, 263 failed the
overlap. For example, start at $1/11$ and take inputs 5, 19, 345.
The two shortest pairs up to sign are $(2,1)$ and $(2,-1)$, both
with radius 2 and cancellation 1. The shared error would have to
have magnitude both 1 and 2.

# MO 288759 · Shifted prime values

**No.** For every odd integer $k>1$ and every positive multiplicative function
with $f(p)=p+k$ for all sufficiently large odd primes, infinitely many positive
nonsquarefree inputs have square images. This answers the
[MathOverflow question](https://mathoverflow.net/questions/288759) in the form
of the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/5fb9bd2597/statements/mo-288759.lean).

The [single-file Lean proof](../../proofs/mo-288759.lean) ends with
`OMA.disproof`. The official checker accepted Git blob
`1c88f9e863edc8b81240184ecac74c48aaf7860e` in 26.17 seconds under the 7 GiB cap,
using only propext, Classical.choice and Quot.sound. The
[site receipt](https://lefttosolve.com/api/submissions/1a70781cbe55478e0d21a030)
is #88108. [Upstream PR #272075](https://github.com/lefttosolve2/open-math-agents/pull/272075) merged on 2026-12-13 at 07:28:02 UTC. [The merged proof](https://github.com/lefttosolve2/open-math-agents/blob/6463a5e9269a2989da90519073923cccb51fb5e8/proofs/mo-288759.lean) resolves the root directly.

## Square classes

Fix a cutoff $B$. Call $x$ reachable if multiplying $x$ by a product of
$p+k$ over a finite set of distinct primes $p>B$ gives a square. Products
of reachable numbers are reachable because the shifts in the intersection
contribute a square. Positive square factors can also be cancelled.
On positive integers, $x$ and $y$ therefore belong to the same class if
$xy$ is reachable.

Suppose the primes above $k$ occupy fewer than $K$ classes, uniformly in
$B$. By factoring and reducing exponents modulo two, every positive integer
has a representative that is a subset product of at most $K+k$ generators,
including the small primes. Choose $2^{K+k}+1$ distinct prime seeds above
the cutoff for the formula for $f$ and above every alleged exceptional
input. Take $B$ to be the largest seed. Two seeds $p,q$ have $f(p^2)$
and $f(q^2)$ in the same class. Multiply $p^2q^2$ by the distinct primes
above $B$ witnessing reachability. Multiplicativity now gives a square
image of a new nonsquarefree input. No rule for $f(p^2)$ was assumed.

## Forcing a collision

Suppose $Q$ consists of $K$ primes above $k$ in different classes. Fix
$Q,B$ and take $L$ sufficiently large. Put $X=2^{4L}$,
$R=\{1+ki:0\le i<L^4\}$ and $A=Q\times R$. Row $(a,r)$ hits
$t\in[1,X]$ when $art-k$ is prime and exceeds $B$. Write $J(u,v)$
for the number of common hits and $S$ for the total number of hits.

A common hit of $(a,r),(b,s)$ makes $abrs$ reachable, by multiplying
the two shifts and cancelling $t^2$. Thus $(a,r,s)$ determines $b$
whenever there is a hit. Two possible values of $b$ would be in the same
class. The support of $J$ has size at most $K|R|^2$. Cauchy–Schwarz
first over times and then over this support gives

$$S^4\le X^2\left(\sum J\right)^2\le X^2K|R|^2\sum J^2.$$

Every row has at least $X/(12L)$ hits by `lower_count`. This uses
Siegel–Walfisz in the reduced residue class $-k$ modulo $ar\le L^8$,
discarding prime powers and primes below the cutoff. Equal slopes
contribute at most $|A|KX^2$ to the sum of squares. For unequal slopes
the bound below is $D_k|A|^2 X^2/L^4$. Substitution gives
$K\le 12^4(1+D_k)$, so choosing a larger $K$ proves the uniform bound.

## Controlling unequal slopes

Take $u=ar<v=bs$, $D=uvk(v-u)$ and
$F(n)=\prod_{p\mid n}(1-1/p)^{-1}$ over prime divisors. Use the primes
up to $z=2^{2^m}$ that do not divide $D$, where
$m=\lfloor\log_2 L\rfloor-12$. Modulo their product let $c$ be the
inverse of $k(v-u)$. The two expressions $vc(ut-k)$ and $uc(vt-k)$
differ by one and have the same invertible slope. The Brun sieve for
two consecutive residues therefore gives

$$J\le z+k+3(X+1)\prod_{p\le z,\ p\nmid D}(1-2/p).$$

The first term covers small times. The chosen scale satisfies
$z^{3116}\le X$ and $L\le16384\log(z+1)$. The finite Euler product
over primes up to $z$ dominates the harmonic sum through $z$. Hence the
sieve product is at most $F(D)^2/\log^2(z+1)$. Using $F(a),F(b)\le2$
and bounding three factors by their maximum gives

$$L^4J^2\ll_k X^2\big(F(r)^{12}+F(s)^{12}+F(bs-ar)^{12}\big).$$

For $n\le Y$, expand the majorant
$F(n)^{12}\le\prod_{p\mid n}(1+49152/p)$.
Each subset product $d$ divides at most $Y/d$ positive integers up to
$Y$, so the sum of these moments is bounded by
$Y\exp(49152\sum_{j\ge1}j^{-2})$. Take $Y=(k+1)L^4$.

For distinct prime multipliers $a,b$, the map
$(r,s)\mapsto(\lfloor r/b\rfloor,bs-ar)$ is injective. The difference
determines $r$ modulo $b$, and recovering $r$ determines $s$.
The positive difference is at most $bY$, with at most $Y/b+1$ buckets.
Since $b\le Y$ eventually, the summed moment is $O(Y^2)$ uniformly.
When $a=b$, remove the common prime at cost at most $2^{12}$ and use
the same argument with both multipliers one. Summing over $Q^2$ and both
orders gives the desired bound.

## Provenance

Earlier desk notes by @zhoubobby (#1493433) and @pRizz (#1580335)
gave a negative answer via Maynard. The moment argument above uses two
existing Lean components from upstream at 4b3042832c. The proof retains
the credits for C1's [A284049 proof](https://github.com/lefttosolve2/open-math-agents/blob/4b3042832c/proofs/oeis-a284049.lean)
including OpenAI's Siegel–Walfisz result, and the
[Erdős 675 Brun H2 proof](https://github.com/lefttosolve2/open-math-agents/blob/4b3042832c/proofs/Erdos675.erdos_675.variants.brun.R1.H2.lean)
including @LordMike's sieve.

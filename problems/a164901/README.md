# A164901 — how many prime squares can occur?

[Shepherd's conjecture](https://oeis.org/A164901) concerns missing consecutive primes.
The upstream reduction's H2 asks whether every term t other than 1 with t + 4 prime
is prime. The merged H1 argument already shows that a composite term must be
a prime square. [Sieve.lean](Sieve.lean) bounds the number of such squares
without assuming H2.

For every sequence satisfying the definition and every integer L ≥ 4096,
`A164901.sparse` proves

$$
\#\{p\in[L,2L]:p\text{ prime and }p^2\text{ a term}\}
\le \lceil 64\log L\rceil^2 .
$$

This is an asymptotic restriction. For example, at L = 4096 the bound is
284089 and there are only 464 primes in that interval. Even one exceptional
root with p² + 4 prime would violate H2. Revisit with a way to force an
earlier pair summing to a multiple of that individual p.

## Argument

Take the R eligible roots between l and u. Let S consist of terms strictly
between u and l². For each eligible p, the residues of S avoid their
negatives modulo p by the greedy rule at p². For the diagonal case, a
multiple of p in S would pair with the earlier term p itself.

Subtract the indicator of the negative residue set from that of the residue
set. Each resulting function equals 1 on S and sums to zero over a period.
For distinct p and q, CRT cancels the product over pq consecutive integers.
Truncating to l² integers costs at most u² − l². Expanding the square of the
sum of all R functions gives

$$
|S|R \le l^2 + R(u^2-l^2).
$$

Every prime in [u + 5, l²) belongs to S, S + 2 or S + 4 by R1.
No term is divisible by 3. Thus for each term x in S, at most one of
x + 2 and x + 4 can be prime. Use x + 4 when x ≡ 1 modulo 3 and
x + 2 otherwise. The union of S and its image under this shift suffices.
Let T count primes in [2L + 5, L²). For any K with KT > 16L², group the
eligible roots in [L, 2L] by the K possible values of ⌊4p²/T⌋.
In a nonempty group let l and u be its endpoints. Then 4(u² − l²) < T
and TR ≤ 2|S|R, giving R ≤ K. This proves `dyadic`.
Mathlib's Chebyshev bound supplies K = ⌈64 log L⌉.

## A logarithmic bound on paper

The following Fourier argument gives **fewer than 58 log L roots**
for L ≥ 4096. Only the preceding squared bound is formalized here.

Use the whole interval at once, taking $N=L^2$, $l=L$, $u=2L$.
Write $M=|S|$. The prime count estimate in `analytic` and the two
choices above give $2M\ge T>N/(4\log L)$.
For every eligible prime p the residue multiplicities $m_j$ of S have
at most $(p-1)/2$ nonzero entries, since opposite residues are forbidden
and zero is excluded. Define

$$
F(t)=\sum_{s\in S} e^{2\pi i(s-N/2)t},\qquad f(t)=|F(t)|^2.
$$

By orthogonality of the p-th roots of unity and Cauchy–Schwarz,

$$
\sum_{a=1}^{p-1}f(a/p)=p\sum_j m_j^2-M^2\ge M^2.
$$

All these reduced fractions over all eligible primes are separated on
the unit circle by at least $\delta=1/(4N)$, by cross multiplication.
On the interval I of length δ centered at each sample t,

$$
f(t)\le \delta^{-1}\int_I f + \tfrac12\int_I |f'|.
$$

Indeed average the fundamental theorem of calculus between t and each
point in I. On each side of t a derivative value is used over at most
half the interval. The intervals have disjoint interiors. Orthogonality
on [0,1] gives $\int f=M$ and $\int |F'|^2\le\pi^2 N^2 M$ because
$|s-N/2|\le N/2$. Thus $\int |f'|\le 2\pi N M$ by Cauchy–Schwarz.
Summing gives $RM^2\le(4+\pi)NM$, hence
$R<8(4+\pi)\log L<58\log L$.

This controls the number of exceptions but does not force any particular
prime p with p² + 4 prime to have an earlier pair summing to zero modulo p.

## Reproduce

From the repository root with the Lean 4.33.1 mathlib cache and upstream
Git snapshot available, run the following in Bash. The three inputs are
unchanged work by @mradon1337, @perturbedmuffin and @MBimrose respectively.

```bash
set -e
d=$(mktemp -d)
rev=58c7071b75f9b786ec1dd98fb578a49ceb91147b
mkdir "$d/OMAStatements" "$d/OMAReductions"
m=$HOME/.cache/lefttosolve-lean/mathlib
export PATH="$HOME/.cache/lefttosolve-lean/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$d:$m/.lake/build/lib/lean:$(echo "$m"/.lake/packages/*/.lake/build/lib/lean | tr ' ' ':')"
build_input() {
  git -C .oma/upstream-lint show "$rev:$1.lean" > "$d/$2.lean"
  scripts/capped.sh lean -j3 -R "$d" -o "$d/$2.olean" "$d/$2.lean"
}
build_input statements/oeis-a164901 OMAStatements/S_oeis_a164901
build_input reductions/oeis-a164901.R1 OMAReductions/R_oeis_a164901_R1
build_input proofs/oeis-a164901.R1.H1 Square
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a164901/Sieve.lean
```

The axiom report for `sparse` lists only propext, Classical.choice and
Quot.sound. This research file imports H1 as Square and supplies no H2 submission.

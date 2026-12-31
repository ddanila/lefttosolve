# Perfect powers among the off-diagonal Leyland numbers

For integers $1 < x < y$, the only perfect powers $x^y+y^x$ are
$2^4+4^2=2^5$ and $2^6+6^2=10^2$. This is the conclusion of the proof in
[Minh Khoa Pham, Corollary 7.1, pp. 14–17](https://hexagonmath.org/pdf/2612.02660v1#page=14),
posted December 16. Here is a check of the match to
[A373867](https://oeis.org/A373867), the elementary bounds and the finite
computations. The preprint's analytic argument remains external.

## Quantifiers

The [OEIS entry](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A373/A373867.seq)
singles out the **values** 32 and 100. The
[site statement by @azmiozgen](https://github.com/lefttosolve2/open-math-agents/blob/32889a971d40f8d3ffc32702e2c1a33cf2766788/statements/oeis-a373867.lean)
singles out the **pairs**. In [Implication.lean](Implication.lean),
`source_iff` proves equivalence. If the value is at most 100 then
$2^y \le x^y \le 100$, so $y < 7$. Lean's kernel checks the pairs left
in this range. The converse follows by substitution. Swapping the
arguments preserves the expression, and diagonal pairs are excluded.

The [corollary](https://github.com/robertkohahimn/rational-kummer-diophantine/blob/f967d133daaeb7c53847a750a379b95ea9cd4edf/paper/main.tex#L577-L687)
can read as an equivalence with a fixed exponent $r$. That is too strong.
For example, 32 is not a square. The proof excludes every solution
$x^y+y^x=z^r$ with $z \ge 1$ and $r \ge 2$ outside the two pairs.
Only this implication, named `Pham`, is needed in `via_paper`. In the
reverse direction the exponent is existential. The Lean proof supplies
5 for the first pair and 2 for the second.

## A weaker analytic input suffices

Write $d=\gcd(x,y)$, $g=\gcd(x^y,y^x)$, $A=x^y/g$, $D=y^x/g$ and
$H=\log A$. Define the finite region by the following bounds.

| First argument | Last second argument | Charge $C$ |
| --- | ---: | --- |
| $2 \le x \le 11$ | 550 | $\log x + \log y$ |
| $x \ge 12$ | 400 | $\log d$ |

For a perfect power outside this region `OutsideEstimate` asks only for

$$12+2\log d < H \quad\Longrightarrow\quad H\le173+23.4C.$$

This weakens the bounds in [§7, equations (7.3)–(7.5)](https://hexagonmath.org/pdf/2612.02660v1#page=16).
The premise implies the stability condition. The computed intercept and
slope for the upper bound are approximately 172.5232121 and 23.3841996,
and $C\ge0$. Pham uses the December 14 OpenAI preprint on the
Erdős–Mollin–Walsh conjecture, in particular
[Theorem 3.5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1396-L1410)
and the [rational estimates in §15](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13239-L13527).
These results and their application to obtain `OutsideEstimate` are
outside the local Lean check.

Lean proves both the premise and the strict opposite of the conclusion
throughout the exterior, without a perfect-power hypothesis.

* For $y\ge551$ use $H\ge y\log x-x\log y$ and
  $\log y\le5.3+y/512$ from the tangent bound on $\log(y/512)$.
  Treat $x=2$ separately from $3\le x\le11$.
* For $x\ge12$ and $y\ge401$, the gap bound is
  $H\ge(y-x)(\log x-1)$. When $d\ge82$, use $y-x\ge d$.
  If $x=d\le81$, use $y-x\ge320$. For $d\le81$ and $x>d$,
  we have $x\ge2d$ and $g\mid d^y$, so $H\ge y\log2$.
  Even $401\log2$ exceeds $173+23.4\log81$.

The lower bounds follow the ideas of the author's
[three elementary Leyland lemmas](https://github.com/robertkohahimn/rational-kummer-diophantine/blob/f967d133daaeb7c53847a750a379b95ea9cd4edf/lean/RationalKummer.lean#L598-L654).
The local proof also checks the numerical comparisons. `via_estimate`
takes exactly `OutsideEstimate` and `FiniteCheck` as mathematical inputs.

## Checking the exceptional case

In Regime 2(b), a prime $p$ common to $g$ and $A+D$ would divide
neither $A$ nor $D$. Write $x=du$, $y=dv$ with coprime $u,v$.
Equality of the valuations in $x^y$ and $y^x$ gives
$v\,v_p(x)=u\,v_p(y)$. Thus $v$ divides the positive integer $v_p(y)$
and $2^v\le dv$. For $d\le80$ this entails $v\le9$.

We can eliminate this entire small-$d$ branch without testing the
quadratic ratio. Given the last inequality, `no_shared_small` proves
$\gcd(g,A+D)=1$ by a kernel check over $1\le u<v\le9$,
$1\le d\le80$, $\gcd(u,v)=1$, $du\ge12$, $dv>400$.
There are 502 such triples before imposing $2^v\le dv$. The only pair
that passes the separate ratio test is $(216,486)$, with
$A/D=2^{1242}3^{378}$. It also has no shared prime.

Regime 2(a) of the preprint treats $A=U^6$, $D=V^6$ with
$\gcd(g,A+D)=1$. Coprimality forces $U^6+V^6$ itself to be an
$r$-th power. For $r\ge3$, [Bennett and Chen, Theorem 1](https://msp.org/ant/2012/6-4/ant-v6-n4-p04-p.pdf#page=4)
applies with $a=U^3$, $b=V$. For squares the author uses Euler's
result on $Y^2=X^3+1$ with $X=(U/V)^2$. These are external results.

## Reproduction

[check.cpp](check.cpp) uses GMP's exact perfect-power predicate on
all 80,901 pairs in the finite region, with no floating-point bound on
the exponent. It checks all 502 triples, testing the reduced numerator
and denominator of $(A/D)/k$ for exact twelfth powers for $k=64,46656$.
It also reproduces the auxiliary Cullen and Woodall search for indices
1 through 400. The hits are 9 and 25 on the plus side and 1 on the
minus side. The program supplies independent evidence for
`FiniteCheck`. It is separate from Lean's kernel.

Run in Bash from the repository root with Lean 4.33.1 on `PATH`,
its matching Mathlib on `LEAN_PATH`, and the GMP C++ headers installed.

```bash
set -euo pipefail
top=$PWD
w="$top/problems/a373867"
work=$(mktemp -d)
cd "$work"
rev=32889a971d40f8d3ffc32702e2c1a33cf2766788
base=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev
mkdir OMAStatements
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
s=OMAStatements/S_oeis_a373867
curl -fsSL "$base/statements/oeis-a373867.lean" -o "$s.lean"
test "$(git hash-object "$s.lean")" = 76af1ef35dde25d8a64930c62be7e3b4d6c12a40
"$top/scripts/capped.sh" timeout 1800 lean -o "$s.olean" "$s.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
"$top/scripts/capped.sh" timeout 1800 c++ -std=c++17 -Wall -Wextra -Werror \
  -pedantic -O2 -fsanitize=undefined -fno-sanitize-recover=all \
  "$w/check.cpp" -lgmpxx -lgmp -o exact
"$top/scripts/capped.sh" timeout 1800 ./exact
```

The original statement has a placeholder warning. Only its type is used.
The comparison took 7.49 seconds with peak process RSS 6,947,200 KiB
under a 7 GiB cgroup limit. All 11 axiom checks show only standard Lean
axioms. The statement and both additional files passed a clean replay.

I also matched the [source archive](https://hexagonmath.org/src/2612.02660v1)
to the [paper and three programs](https://github.com/robertkohahimn/rational-kummer-diophantine/tree/f967d133daaeb7c53847a750a379b95ea9cd4edf/paper).
All three programs passed offline. The unchanged `lean/RationalKummer.lean`
at that revision ran in 28.40 seconds and printed 22 axiom checks, all
standard. This is a partial formalization of the paper. Neither Lean
file by itself supplies an unconditional solution for the site.

The SHA-256 digests are
`8bdb7ded2abb55b4bba1282f51c5e2cfbe4060499c181d1254d00a45b56a8ca9`
for the PDF and
`c1ece591fc2ee4e9f668e23dcb6a734d4f59d5183b35cae6c8c998bf81042b5a`
for the source archive.

On December 31 at 10:13 UTC, the desk saved [report 3410086](https://lefttosolve.com/api/desk/board?problem=oeis-a373867)
for [this claim](https://lefttosolve.com/p/oeis-a373867). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).

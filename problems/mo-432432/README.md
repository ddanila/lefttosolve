# Powerful values of z³ + 1

The [site statement](https://lefttosolve.com/p/mo-432432) is the
specific cubic question in [MathOverflow 432432](https://mathoverflow.net/questions/432432).
It asks for **integers**. In the site's divisibility convention the values
0 and 1 of the polynomial pass, giving inputs −1 and 0. The remaining
inputs are 2 and 23, since the corresponding values are $3^2$ and
$2^3\cdot3^2\cdot13^2$.

**What Lean checks.** The finite result `CubicNeighbour.finite_signed`
is unconditional. For every $|z|<2^{28}$ the prime-divisibility test
forces one of those four inputs. The separate theorem `using_height`
proves the exact full equivalence from an explicit bound for adjacent
positive integers. The analytic bound is external. This is evidence for
a publication report. It does not supply a standalone site proof.

## Publications and comparison

Take $A=|z|^3$ and $B=|z^3+1|$. For $z\ne -1,0$ these are positive
and differ by one in absolute value. Every prime of $A$ occurs at
least three times. The condition in the question is equivalent to every
prime of $B$ occurring at least twice, as proved in `cast_criterion`.
The two possible pairs have $B>A$, which forces the positive sign.

* [Santiago Pineda Montoya, December 23, Corollaries C and D](https://hexagonmath.org/pdf/2612.06748v1#page=3)
  give the exact-power result. [Theorem 6.4](https://hexagonmath.org/pdf/2612.06748v1#page=37)
  identifies both allowed pairs. The [relative bound, Theorem 5.9](https://hexagonmath.org/pdf/2612.06748v1#page=29)
  gives $\max(A,B)<2^{81}$ at distance one. For $A=1$ the only
  positive neighbor would be 2, which fails the test.
* [justin, December 16, Theorem 1](https://hexagonmath.org/pdf/2612.02830v1#page=1)
  gives $\max(A,B)<2^{84}$ using profile B. Its [Corollary 2](https://hexagonmath.org/pdf/2612.02830v1#page=2)
  lists precisely $(8,9)$ and $(12167,12168)$ using the computations of
  [Jain](https://doi.org/10.5281/zenodo.25139770) or
  [Cameron](https://github.com/CameronBenT93/erdos-366). Lean's
  `from_classification` specializes that result directly. Our finite
  proof needs neither external computation.

Both routes to the relative bound depend on the independent-orders
inequality, its coefficient change and the local frame conventions in
[OpenAI, December 14, Theorem 10.2 and Lemma 10.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16138-L16426).
The papers are preprints. I checked the theorem inputs and the numerical
specialization below. I did not formalize the spectral argument or the
local comparison estimates.

## Independent numerical check of the larger cutoff

[profile.py](profile.py) recomputes the profile B estimates in the
[December 16 source](https://hexagonmath.org/src/2612.02830v1).
Its archive contains `main.tex`. The three supplementary programs named
in the appendix were absent. This calculation uses rational intervals
for the algebraic endpoints throughout. It bounds each logarithm by
a series for twice the inverse hyperbolic tangent with an explicit
remainder and uses integer powering to round the two roots upward.

The script computes the same-mark, reflected and contact terms, both
positive-weight adjustments and the successive-kernel savings by
subdividing each base interval at every order change. It verifies all
11 inequalities at 2 and all 7 at 3. The largest residuals are below
−0.19452302830 and 8.30023650663 respectively. The gain exceeds
1.36125855606 and the upper estimate for $\Phi$ is below 0.14554556562.
Even the less precise printed bounds give
$C_*/((s-1)\log 2)<83.64596213094$.
At distance one the two endpoints are coprime and every deficiency
weight in the primitive inequality vanishes. An endpoint as large as
$2^{84}$ would therefore contradict this strict inequality.

## The finite certificate

[Implication.lean](Implication.lean) imports the original signed split by
[@vincentmele](https://github.com/lefttosolve2/open-math-agents/pull/177774)
and [@NotAnonymous33's factor lemmas](https://github.com/lefttosolve2/open-math-agents/blob/c25586388b36a7fa3c19be165d25790f3ac50ba8/reductions/mo-432432.R2.H1.R1.lean).
The latter credits the earlier R1 work. The upstream statement is used
only for its type.

1. Put $t=|z+1|$. Outside the immediate cases $t>0$. The identity
   $z^2-z+1=(z+1)(z-2)+3$ separates all primes other than 3.
   Thus the integer $m$ defined by taking $t$ if $3\nmid t$ and
   $3t$ otherwise is powerful.
   Write $m=a^2b^3\le 3\cdot2^{28}$. This forces $1\le b\le930$.
2. [generate.py](generate.py) covers every allowed $a$ in those rows
   and checks both $z=t-1$ and $z=-t-1$. There are 71,862 products
   before removal of repeated representations or out-of-range values.
   The 51 small inputs from −26 to 24 have their own kernel proof.
3. For each larger case the certificate gives a divisor $d>1$ of $B$
   coprime to $B/d$. A gcd with $(2^g)!$ and the strict bound
   $d<(2^g+1)^5$ imply that $d<p^5$ for every prime $p$ of $d$.
   If $B$ were powerful, so would be $d$, forcing it to be a square
   or a prime cube by the imported `rough_shape`. Consecutive square
   and cube brackets exclude both. The kernel checks the divisibility,
   gcd, bounds and coverage, so it need not trust the generator.
4. The encoding uses one bit for an unused slot, 24 bits for each
   small divisor with its two roots and 107 for a larger one. There
   are 33,274, 81,306 and 29,144 slots of the three kinds respectively.
   This reduces the generated Lean file from 4,002,315 to 1,525,562
   bytes. No native decision procedure is used.

A separate [trial-division check](check.py) enumerates a superset
using either $t$ or $3t$ powerful. When $3\mid t$, the quadratic
factor is 3 modulo 9. Removing its factor of 3 leaves a cofactor
coprime to the linear factor. Once all primes below $p$ have been
removed and the remainder is below $p^3$, a powerful remainder
must be a square. The script tests 45,879 negative and 45,879
nonnegative inputs and returns exactly the four given above.

## Recheck

From the repository root in Bash, with Lean 4.33.1 on `PATH` and the
matching Mathlib on `LEAN_PATH`, run the following. The two unchanged
merged reductions use the prebuild allowance. The upstream statement
has its original placeholder warning. All 14 axiom checks in the final
file report only standard Lean axioms, including `finite_signed` and
`using_height`.

```bash
set -euo pipefail
top=$PWD
w="$top/problems/mo-432432"
work=$(mktemp -d)
cd "$work"
rev=c25586388b36a7fa3c19be165d25790f3ac50ba8
base=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev
mkdir OMAStatements OMAReductions
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
fetch_and_build() {
  local name=$1 path=$2 sha=$3 cap=$4
  curl -fsSL "$base/$path.lean" -o "$name.lean"
  test "$(git hash-object "$name.lean")" = "$sha"
  CAP_GB="$cap" "$top/scripts/capped.sh" timeout 1800 lean -o "$name.olean" "$name.lean"
}
fetch_and_build OMAStatements/S_mo_432432 statements/mo-432432 \
  6df10c24803796040047a74cadc5b5e973dec551 7
fetch_and_build OMAReductions/R_mo_432432_R2 reductions/mo-432432.R2 \
  d51e12e2bacef44262fe58b554390278da361bb8 16
fetch_and_build OMAReductions/R_mo_432432_R2_H1_R1 reductions/mo-432432.R2.H1.R1 \
  a9316cd4cd8a69f9f33f185ae8b84a06b913716f 16
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/profile.py"
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py"
cp "$w/Implication.lean" Complete.lean
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/generate.py" >> Complete.lean
echo '443f4e1e0582a34a953bf88f5f7d5ca9cb610755ac60869a944008503287e4ca  Complete.lean' | sha256sum -c
"$top/scripts/capped.sh" timeout 1800 lean Complete.lean
```

The two Lean runs took 252.64 and 253.58 seconds under
`scripts/capped.sh` with a 7 GiB cgroup limit. Peak process RSS was
8,057,408 and 8,061,248 KiB. Both files had the same digest.
RSS also counts memory-mapped pages, so it is a separate measure.
The prebuilds peaked at 6,616,104 and 6,659,856 KiB respectively across both runs.
This was a local kernel check. The site checker requires a proof
without the extra height hypothesis.

The checked PDF digests (SHA-256) are
`95ea03f95b356329e70c883fd87b20e26700776a2db436ce599b4e8b5b3f97b4`
for December 16 and
`f032a4e2837321c9456121b38aa578f37551db416f8e3e054b811704885eb778`
for December 23.

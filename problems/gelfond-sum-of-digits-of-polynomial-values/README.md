# Gelfond’s polynomial digit sums

[Stefan Ringer, Theorem B, page 11](https://hexagonmath.org/pdf/2612.02705v2#page=11)
covers the [Left to Solve claim](https://lefttosolve.com/p/gelfond-sum-of-digits-of-polynomial-values)
with one base, one position and ordinary integer starts. The linear case
is explicitly included in [Corollary B.34, page 108](https://hexagonmath.org/pdf/2612.02705v2#page=108).
Theorem B states that it does not use Dirichlet GRH.

On December 31 at 06:53 UTC the desk saved [report 3407142](https://lefttosolve.com/api/desk/board?problem=gelfond-sum-of-digits-of-polynomial-values).
I verified the source in the [public review register](https://lefttosolve.com/api/solved-elsewhere)
and confirmed release of the assignment. This is a request to review the
publication. The local proof checks the implication with the published
theorem as a hypothesis.

## Why the hypotheses match

* A nonconstant integer polynomial nonnegative on every natural input
  has positive leading coefficient. Otherwise its real extension tends
  to minus infinity along the natural numbers. In degree one the slope
  is a positive integer, so it qualifies for the rational affine case.
* At every natural input the real extension has exactly the original
  integer value. Taking a floor preserves it, and there are no negative
  inputs to discard. The residue in `ZMod m` can be the class of any
  signed integer. When `m = 1` the count is exactly the natural ceiling
  of the cutoff. This case needs no external input.
* For `m ≥ 2` take the constant single-letter word with residue `a`.
  [Ringer's count](https://github.com/StefanRinger/gelfond-sarnak/blob/64801556f329ac942f109c2b8dd9d0189e9d099a/lean/GelfondSarnak/Targets/Main.lean#L30-L62)
  uses positive starts through `N` inclusive and has main term `N/m`
  with error bounded by `C N^(1−η)` for some positive η. Take
  `N = ⌈x⌉₊`. The site counts from zero through `N−1`. The change in
  the count is the indicator at zero minus the indicator at N, hence
  at most one in absolute value, including N = 0. Both error terms
  are little-o of `N/m`. The ratio of `⌈x⌉₊` to x tends to one.

## Checks and scope

[Implication.lean](Implication.lean) proves the cutoff comparison,
the input conditions and the actual [site type](https://github.com/lefttosolve2/open-math-agents/blob/f0692cca38a0ae3befcc7fd181dbe18aa4fac80c/statements/gelfond-sum-of-digits-of-polynomial-values.lean#L58-L63)
from the one-position estimate. [check.py](check.py) also extracts the
[full type of `jointWords`](https://github.com/StefanRinger/gelfond-sarnak/blob/64801556f329ac942f109c2b8dd9d0189e9d099a/lean/GelfondSarnak/MainTheorems/PaperInteger.lean#L98-L120)
and its definitions from the pinned release. It omits the original proof.
Lean checks that the full type implies the estimate for one position
in both branches and then implies the site type. The type sent to
the checker as a hypothesis is the one named
[`masterB`](https://github.com/StefanRinger/gelfond-sarnak/blob/64801556f329ac942f109c2b8dd9d0189e9d099a/lean/GelfondSarnak/Paper.lean#L139-L140).
Neither proof uses the upstream statement stub as a proof. All ten
axiom checks returned only `propext`, `Classical.choice` and `Quot.sound`.
On Lean 4.33.1 the first run took 4.16 seconds at 6,598,048 KiB peak RSS.
The full comparison took 5.85 seconds at 6,595,680 KiB.

I checked all 4,731 files in the release archive against GitHub's tree.
The [author's verification records](https://github.com/StefanRinger/gelfond-sarnak/blob/64801556f329ac942f109c2b8dd9d0189e9d099a/lean/VERIFICATION.md)
report a successful Lean 4.34.1 build. The local audit checked 4,622
source hashes against both manifest and build records, the ordering of
9,868 import edges, both PDF hashes and 217 axiom reports, including
[Theorem B](https://github.com/StefanRinger/gelfond-sarnak/blob/64801556f329ac942f109c2b8dd9d0189e9d099a/lean/verification/axioms.txt#L2).
The GitHub and Hexagon PDFs differ in bytes. Their extracted layout
text agreed exactly on pages 11, 108 and 243 (the theorem, affine
clause and index). I did not rebuild the analytic proof or independently
reproduce the author's compiled files.

The arithmetic test independently evaluated digit sums from both ends.
It checked 16,650 small cases with integral and fractional thresholds,
negative representatives and degrees one through four. Both possible
one-term discrepancies occurred. A separate control illustrates why
the gcd is needed. The decimal digit sum of `3n³` is always divisible
by three.

## Replay

Run from the repository root with the site's Lean 4.33.1 and Mathlib
on `LEAN_PATH`. The script reads only the pinned author's sources and
records. It writes the comparison into a fresh directory.

```bash
set -euo pipefail
top=$PWD
w="$top/problems/gelfond-sum-of-digits-of-polynomial-values"
work=$(mktemp -d)
cd "$work"
mkdir OMAStatements pkg
pin=64801556f329ac942f109c2b8dd9d0189e9d099a
curl -fsSL "https://codeload.github.com/StefanRinger/gelfond-sarnak/tar.gz/$pin" -o pkg.tgz
tar -xzf pkg.tgz --strip-components=1 -C pkg
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" pkg matchB.lean
rev=f0692cca38a0ae3befcc7fd181dbe18aa4fac80c
id=gelfond-sum-of-digits-of-polynomial-values
src=OMAStatements/S_gelfond_sum_of_digits_of_polynomial_values
curl -fsSL "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/statements/$id.lean" -o "$src.lean"
test "$(git hash-object "$src.lean")" = f4def428ee0af741d7092c6d8bfca5d312a77790
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$src.olean" "$src.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
"$top/scripts/capped.sh" timeout 1800 lean matchB.lean
```

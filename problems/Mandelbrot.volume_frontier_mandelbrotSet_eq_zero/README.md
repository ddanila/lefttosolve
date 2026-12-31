# Area of the Mandelbrot boundary

The [site question](https://lefttosolve.com/p/Mandelbrot.volume_frontier_mandelbrotSet_eq_zero)
asks whether the boundary of the quadratic Mandelbrot set has zero
planar Lebesgue measure. Its [Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Mandelbrot.lean#L164-L167)
uses `volume (frontier mandelbrotSet)` in ℂ. The [orbit comparison](../Mandelbrot.MLC/Implication.lean)
checks the equivalence between nonescape and bounded critical orbit.

## What the sources establish

Manvir Jaswal states this conclusion in [Theorem 1.2, page 2](https://zenodo.org/records/25506929/files/jaswal-mandelbrot-locally-connected.pdf#page=2)
of [version 3, December 21](https://doi.org/10.5281/zenodo.25506929).
The [proof on page 19](https://zenodo.org/records/25506929/files/jaswal-mandelbrot-locally-connected.pdf#page=19)
needs two facts from complex dynamics.

1. The exceptional set of boundary parameters with finitely many
   renormalization levels has area zero, including the case of no level.
2. At every remaining point, arbitrarily small neighborhoods contain
   interior disks with a fixed positive fraction of the radius. The
   fraction may depend on the point. See the [three infinite-level cases](https://github.com/elliotglazer/mlc-audit/blob/242eef79a65955d26c7975f92cfb57486daa4030/manuscript/assessment.md#interior-disks-at-a-sequence-of-radii)
   and the [supplementary estimates](https://github.com/elliotglazer/mlc-audit/blob/242eef79a65955d26c7975f92cfb57486daa4030/verification/d/d-area.md).

For the first input, [finding E09](https://github.com/elliotglazer/mlc-audit/blob/242eef79a65955d26c7975f92cfb57486daa4030/FINDINGS.md#e09)
in Elliot Glazer’s AI-assisted audit flags an important citation issue.
The original reference announces a result whose proof was listed as in
preparation. The [audit’s replacement argument](https://github.com/elliotglazer/mlc-audit/blob/242eef79a65955d26c7975f92cfb57486daa4030/verification/d/d-area.md#a-published-replacement-for-the-finite-level-part)
uses Avila, Lyubich and Shen’s complex parameter results in
[Corollary 5.5](https://ems.press/content/serial-article-files/31753#page=22)
and [Theorem 6.3](https://ems.press/content/serial-article-files/31753#page=25).
After removing neutral and postcritically finite parameters, which form
a null set, these give the first proper copy almost everywhere on the
boundary. For a finite tower, straighten at the last copy. The resulting
boundary point cannot have another proper copy, since it would extend the
tower. Transfer that null set back in countably many local quasiconformal
charts. Restore each omitted satellite cusp separately as a singleton.
The audit explains the details of [this transfer](https://github.com/elliotglazer/mlc-audit/blob/242eef79a65955d26c7975f92cfb57486daa4030/verification/f/finite-area.md).

The report concerns a public preprint with supplementary arguments.
It leaves the dynamics and these corrections for review. I have not
independently rebuilt those arguments in Lean. Kurik’s formalization
of local connectivity alone does not imply the area result.

## Measure argument checked in Lean

[Implication.lean](Implication.lean) proves the deduction for any set in
the complex plane. It then specializes to the exact target with the two
inputs above as explicit hypotheses.

For almost every boundary point the moving-ball density theorem holds
simultaneously for all natural dilation factors. If a point admits disks
of radii κrₙ in the interior within distance rₙ, use the same centers
and **closed** balls of radii κrₙ/2. For any natural k greater than 2/κ,
their k-fold enlargements contain the point. The boundary occupies none
of each closed ball, so the density ratios are constantly zero. This
contradicts convergence to one. The exceptional null set does not affect
the conclusion. No measurable choice of centers or uniform κ is needed.

Lean 4.33.1 checked the three theorems under 7 GiB. Each uses only
`propext`, `Classical.choice` and `Quot.sound`. The open statements in
the imported module provide the target type only.

## Reproduce the checks

Use [Glazer’s audited revision](https://github.com/elliotglazer/mlc-audit/tree/242eef79a65955d26c7975f92cfb57486daa4030)
as `AUDIT` and the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
as `FC`. Start in this repository with Lean 4.33.1 on `PATH` and an
absolute `LEAN_PATH` including the built FormalConjecturesUtil and mathlib.
The commands read the pinned Zenodo record and its PDF.

```sh
set -eu
top=$PWD
work=$(mktemp -d)
curl -fsSL "https://zenodo.org/api/records/25506929" -o "$work/zen"
curl -fsSL "https://zenodo.org/records/25506929/files/jaswal-mandelbrot-locally-connected.pdf" -o "$work/jf.pdf"
v=FormalConjectures/Wikipedia/Mandelbrot
folder=problems/Mandelbrot.volume_frontier_mandelbrotSet_eq_zero
python3 "$folder/check.py" "$work/zen" "$work/jf.pdf" "$AUDIT" "$FC/$v.lean"
mkdir -p "$work/FormalConjectures/Wikipedia"
cp "$folder/Implication.lean" "$work/"
cd "$FC"
export LEAN_PATH="$work:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1
CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean -o "$work/$v.olean" "$v.lean"
CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean "$work/Implication.lean"
```

[check.py](check.py) matches the authorship, date and edition, compares
the manuscript to the audit’s SHA-256, and checks six audit files and
the Formal Conjectures module. It rejected each of nine altered inputs
in separate tests.

On December 31 at 04:06 UTC, the desk saved [report 3404852](https://lefttosolve.com/api/desk/board?problem=Mandelbrot.volume_frontier_mandelbrotSet_eq_zero)
for [this claim](https://lefttosolve.com/p/Mandelbrot.volume_frontier_mandelbrotSet_eq_zero). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).

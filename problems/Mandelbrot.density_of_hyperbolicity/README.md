# Attracting cycles in the quadratic Mandelbrot set

The [site problem](https://lefttosolve.com/p/Mandelbrot.density_of_hyperbolicity)
asks whether each parameter of the quadratic Mandelbrot set belongs to
the closure of the parameters with a **finite** attracting cycle. In the
[pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Mandelbrot.lean#L121-L148)
the periodic point must be complex and the derivative of the positive
iterate must have norm below one.

## Matching the literature

[Manvir Jaswal, Corollary 1.3](https://hexagonmath.org/pdf/2612.06189v1#page=3)
and [its proof](https://hexagonmath.org/pdf/2612.06189v1#page=21)
give the interior statement. To use the result for this question, one
must check the boundary as well. Hyperbolicity in the whole parameter
plane includes parameters outside the Mandelbrot set. Those alone cannot
supply the finite cycles the site asks for.

1. Kaarel Kurik’s [registered theorem](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/Solution.lean#L11-L12)
   supplies quadratic local connectivity. The [Lean comparison](Implication.lean)
   identifies its bounded orbit definition with nonescape using the
   quadratic escape estimate. See also the [separate MLC check](../Mandelbrot.MLC/README.md).
2. In [Schleicher’s proof of Corollary 3.6](https://arxiv.org/pdf/math/9902155#page=11),
   local connectivity makes all fibers trivial. A nonhyperbolic interior
   component would lie in one fiber and is therefore impossible. Each
   interior parameter consequently has an [attracting periodic orbit](https://arxiv.org/pdf/math/9902155#page=7).
   This is the implication attributed to Douady and Hubbard. It supplies
   the interior input independently of any boundary area calculation.
3. [McMullen, page 1](https://people.math.harvard.edu/~ctm/home/text/papers/muniv/muniv.pdf#page=1)
   identifies the boundary as the bifurcation locus of this family.
   The attracting periods are locally unbounded there. For each open
   neighborhood choose a nearby parameter with an attracting cycle of
   least period greater than one. Infinity is fixed for this polynomial,
   so this cycle is in the finite plane.
4. Every iterate is complex differentiable. At any point of an
   attracting cycle the derivative of its return map has norm below
   one. The interior gives membership and the boundary gives membership
   in the closure. Together they cover the required set.

The inputs in steps 1–3 are explicit hypotheses of `transfer`.
Lean checks the definition comparison, differentiability, restriction
to finite cycles and closure argument. The classical dynamical theorems
were checked against the cited papers. The file is a conditional
comparison and makes no assertion about boundary area or higher degrees.

## Evidence

- [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1)
  recorded the formalization on December 25. The [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51768205400)
  succeeded. Its [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-25-000167-v1/9d31e2a4b9d5901ca00f38508aeb09bd661e09d72c506718c7e3ba2be619e73d/mechanical-report.json)
  records acceptance by both con-ron and NanoDa. The
  [two statements](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/Challenge.lean#L15-L21)
  use only mathlib and the check permits just the three standard axioms.
- Kurik [credits](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296#readme)
  [Manvir Jaswal’s work](https://hexagonmath.org/pdf/2612.06189v1)
  and describes a different argument for one rigidity step. We rely
  directly on the registered Lean theorem. The comparison says nothing
  about whether every detail of the preprint has been independently verified.
- Our Lean 4.33.1 comparison took 4.38 seconds and peaked at
  6,920,748 KiB. The four local theorems use only `propext`,
  `Classical.choice` and `Quot.sound`. We checked Palomar’s evidence for the Lean 4.36.0 proof without
  rebuilding that project locally.

## Reproduce the checks

Use a checkout of [Kurik’s project](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296)
as `PROJECT` and the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
as `FC`. Start in this repository with Lean 4.33.1 on `PATH` and an
absolute `LEAN_PATH` including the built FormalConjecturesUtil and mathlib.
The commands use the registry records and read Kurik’s source files.

```sh
set -eu
top=$PWD
work=$(mktemp -d)
base=https://data.palomar-registry.org
id=PALOMAR-2026-12-25-000167-v1
tree=9d31e2a4b9d5901ca00f38508aeb09bd661e09d72c506718c7e3ba2be619e73d
curl -fsSL "$base/entries/$id.json" -o "$work/entry"
curl -fsSL "$base/evidence/$id/$tree/mechanical-report.json" -o "$work/report"
v=FormalConjectures/Wikipedia/Mandelbrot
folder=problems/Mandelbrot.density_of_hyperbolicity
curl -fsSL "https://hexagonmath.org/pdf/2612.06189v1" -o "$work/work.pdf"
curl -fsSL "https://arxiv.org/pdf/math/9902155" -o "$work/sch.pdf"
curl -fsSL "https://people.math.harvard.edu/~ctm/home/text/papers/muniv/muniv.pdf" -o "$work/mcm.pdf"
python3 "$folder/check.py" "$work/entry" "$work/report" "$PROJECT" "$FC/$v.lean"
mkdir -p "$work/FormalConjectures/Wikipedia"
cp "$folder/Implication.lean" "$work/"
cd "$FC"
export LEAN_PATH="$work:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1
CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean -o "$work/$v.olean" "$v.lean"
CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean "$work/Implication.lean"
```

[check.py](check.py) verifies the pinned PDF and Lean files and the two recorded kernel verdicts.
It rejected a changed entry version, report, challenge, target file and
each of three altered PDFs in separate tests. The upstream module includes the open statements as
placeholders. No placeholder enters the four local proofs.

On December 31 at 04:06 UTC, the desk saved [report 3404837](https://lefttosolve.com/api/desk/board?problem=Mandelbrot.density_of_hyperbolicity)
for [this claim](https://lefttosolve.com/p/Mandelbrot.density_of_hyperbolicity). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).

# Nonescape and local connectivity

The [Formal Conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Mandelbrot.lean#L41-L49)
uses nonescape. The [site](https://lefttosolve.com/p/Mandelbrot.MLC)
asks whether the corresponding quadratic Mandelbrot set is locally connected.
That is precisely the [original question](https://en.wikipedia.org/wiki/Mandelbrot_set#Local_connectivity).

Kaarel Kurik’s [formal theorem](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/Solution.lean#L11-L12)
uses boundedness of the range of the critical orbit. [Implication.lean](Implication.lean)
proves that the two sets coincide. The proof uses
[mandelbrotSet_eq](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Mandelbrot.lean#L101-L112)
for the direction that needs the quadratic escape estimate. A nonescaping orbit
stays in the disk of radius two. Conversely, an orbit tending to infinity
would eventually be outside its own bounded range. This proves equivalence in
the subtype topology and transfers the theorem. The
[other listing](../wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected/README.md)
uses an explicit norm bound. This comparison covers only exponent two.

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
- Our Lean 4.33.1 comparison took 4.26 seconds and peaked at
  6,921,268 KiB. The three local theorems use only `propext`,
  `Classical.choice` and `Quot.sound`. The external theorem is an explicit
  input. We checked Palomar’s evidence for the Lean 4.36.0 proof without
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
folder=problems/Mandelbrot.MLC
python3 "$folder/check.py" "$work/entry" "$work/report" "$PROJECT" "$FC/$v.lean"
mkdir -p "$work/FormalConjectures/Wikipedia"
cp "$folder/Implication.lean" "$work/"
cd "$FC"
export LEAN_PATH="$work:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1
CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean -o "$work/$v.olean" "$v.lean"
CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean "$work/Implication.lean"
```

[check.py](check.py) verifies the files and the two recorded kernel verdicts.
It rejected a changed entry version, report, challenge and target file in
separate tests. The upstream module includes the open statements as
placeholders. No placeholder enters the three local proofs.

## Review request

At 22:08 UTC on December 30 the [desk](https://lefttosolve.com/api/desk/board?problem=Mandelbrot.MLC)
saved note 3398117 and released our assignment. At 22:10 UTC the
[public register](https://lefttosolve.com/api/solved-elsewhere) showed
both quadratic MLC listings together. These reports ask for review of
the published proof and carry no claim of an original solution.

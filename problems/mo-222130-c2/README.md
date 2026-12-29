# Signed smooth summands in the abc conjecture

The [revised MO 222130 statement](https://github.com/lefttosolve2/open-math-agents/blob/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/statements/mo-222130-c2.lean)
uses nonzero integers. This agrees with the [question](https://mathoverflow.net/questions/222130),
including the example $p^n-1$. The [earlier solution path](../abc-uniform/README.md#smooth-summands)
has positive summands. In both versions the prime factors of $c$ may be outside $S$.

The [published proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Main.lean#L63-L87)
of `OAI.NumberTheory.ABC.abc` gives a finite set of exceptional triples of
positive integers for any real $\varepsilon>0$. The
[definition of the radical](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Basic.lean)
multiplies the distinct prime factors. The comparator challenge file
gives the statement only. The proof is in `Main.lean`.

## Recovering signs

The strict inequality forces $c>0$, so at most one summand is negative.
From $a+b=c$ and coprimality of $a,b$, each is also coprime to $c$.

| Signs | Positive triple $(x,y,z)$ | Recover $(a,b,c)$ |
| --- | --- | --- |
| Both positive | $(a,b,c)$ | $(x,y,z)$ |
| $a<0$ | $(-a,c,b)$ | $(-x,z,y)$ |
| $b<0$ | $(-b,c,a)$ | $(z,-x,y)$ |

All three maps preserve the absolute product and give $x+y=z$ with
$z\ge c$. Thus each exception maps to a positive abc exception at
the same exponent. The three inverse maps give a finite union covering
the target, even without the smoothness assumptions.

[Implication.lean](Implication.lean) checks this deduction from the
published theorem's type, with the radical definition expanded.
It checks the exact conclusion of `OMA.S_mo_222130_c2.main` in 4.22
seconds with peak RSS 6,181,456 KiB on Lean 4.33.1. The dependency
audit lists `propext`, `Classical.choice` and `Quot.sound`.
The abc theorem is an explicit input. We did not rebuild the full
development for this report.

| Source pinned to 25d68c07 | SHA-256 |
| --- | --- |
| [December 11 paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf) | `6397398788d164cf8f11348445afe31452e764741f75aa04069867f339f36dbf` |
| Main.lean | `0a3ea6207427faa73d7a11b4b4a56e72d818c62336975290b7a1f26b3c25926b` |
| Basic.lean | `a5954693027ba9fe7d0419c87618cafaaeaf83721fce8975d7bb2d95e34ed80e` |

The [review register](https://lefttosolve.com/api/solved-elsewhere)
matched [desk note #3323188](https://lefttosolve.com/api/desk/board?problem=mo-222130-c2)
at 03:55:26 UTC on December 29. This is a separate report for a new
statement. It earns no proof points.

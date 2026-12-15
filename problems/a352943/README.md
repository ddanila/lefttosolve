# A352943 — unused terms sharing a factor with the sum of the two largest

The stock checker accepted [positivity](../../proofs/oeis-a352943.R1.H1.lean)
and [injectivity](../../proofs/oeis-a352943.R1.H2.lean) separately against
[PR #205829](https://github.com/lefttosolve2/open-math-agents/pull/205829),
parent blob `8217ab88789c79520209819d0ce733e7f004d385`. Both files use the
[OEIS rule](https://oeis.org/A352943) with initial values 1 and 2.

In a positive prefix of length at least two, sorting preserves positivity.
Write S for the sum of the first two sorted entries and M for the largest
old value. Then S ≥ 2 and S(M+1) is admissible. Hence the least admissible
value exists and is positive and fresh. To compare two indices, read them
in a common reversed prefix, which has no duplicates.

## Remaining H3 — a verified divisibility criterion

[Recurrence.lean](Recurrence.lean) proves that both surjectivity and
the full permutation conjecture are equivalent to the following condition. For each prime p,
infinitely many stages have p dividing S.

* Necessity follows by considering the distinct terms p², p³, … . None
  is an initial term. At the stage when such a power is chosen, its common
  factor with S forces p to divide S.
* Conversely, if m > 1 is missing, choose a prime p dividing m. Every
  stage with p dividing S has m available, so the greedy choice is at
  most m. Injectivity permits only finitely many such stages.

The theorem `occurs_of_hits` gives a finite sufficient condition. For
m ≥ 3 and a fixed prime divisor p of m, any m−2 distinct stages with
p dividing S force m to occur. Otherwise the choices would inject those
stages into the m−3 integers in [3,m), since 1 and 2 were already used.

The unresolved point is to prove recurrence
of divisibility for each p as the largest two entries change. Many steps
can share the same S, but each fixed S lasts only finitely long by
injectivity and boundedness of the old maximum during those steps.

## Local verification

The three axiom reports in Recurrence.lean contain only propext,
Classical.choice and Quot.sound. The file imports only Mathlib and the
catalog definitions. With Lean 4.33.1 and the platform Mathlib on PATH
and LEAN_PATH, run from the repository root:

```bash
set -eu
src=.oma/upstream-lint/statements/oeis-a352943.lean
test "$(git hash-object "$src")" = 03530e998898af52d897b2020d734d848cbc0bab
work=$(mktemp -d .oma/recurrence.XXXXXXXX)
mkdir "$work/OMAStatements"
mod="$work/OMAStatements/S_oeis_a352943"
sed '/^theorem main/,$d' "$src" > "$mod.lean"
echo 'end OMA.S_oeis_a352943' >> "$mod.lean"
scripts/capped.sh lean -j3 -o "$mod.olean" "$mod.lean"
LEAN_PATH="$PWD/$work:$LEAN_PATH" scripts/capped.sh lean -j3 \
  -DautoImplicit=false -DrelaxedAutoImplicit=false problems/a352943/Recurrence.lean
```

This omits the catalog conjecture itself from the local import.
The equivalence is a research result and does not discharge H3.

# A275494 and infinitely many primitive weird numbers

[OEIS A275494](https://oeis.org/A275494/internal) counts primitive weird
numbers between consecutive powers of two. The [Lean question](https://github.com/lefttosolve2/open-math-agents/blob/78200143bb8699ca0e429bc10816680c728a3820/statements/oeis-a275494.lean#L22-L27)
asks whether infinitely many primitive weird numbers exist. It requires no
bound on how many lie in each interval.

At 21:14 UTC on December 30 the public register recorded the preprint
in [report 3396563](https://lefttosolve.com/api/desk/board?problem=oeis-a275494).
The first response confirmed the note alone. A separate read matched the
URL, author and timestamp. This is a request for review with no new
proof filing or claim to the original solvers’ credit.

The same theorem supplies [the decimal counting limit](../a275491/README.md),
[the decimal interval question](../a275492/README.md) and [the binary
cumulative question](../a275493/README.md). Each has a separate Lean
comparison with its own definitions, statement file and report.

## Two ways to check the statement

1. Damian Reda’s [December 29 preprint, Theorem 1](https://hexagonmath.org/pdf/2612.10786v1#page=1)
   gives a positive lower bound for the count of primitive weird numbers
   of the form `2^k p q` for every sufficiently large `k`. These numbers
   exceed any fixed bound as `k` increases. [Implication.lean](Implication.lean)
   derives the claim from the exact inequality of [pair_count](https://github.com/damred/erdos-470-ii/blob/c598ee1d0e4e0f5975c49db808e818d5ccb89d43/Erdos470Paper1Answer.lean#L82-L89).
   The same file checks that Reda’s [erdos_470_ii](https://github.com/damred/erdos-470-ii/blob/c598ee1d0e4e0f5975c49db808e818d5ccb89d43/Erdos470Paper1Answer.lean#L102-L104)
   has precisely the desired content. The [predicate](https://github.com/damred/erdos-470-ii/blob/c598ee1d0e4e0f5975c49db808e818d5ccb89d43/Erdos470Paper1Answer.lean#L18-L22)
   rules out a weird proper divisor.
2. [Compose.lean](Compose.lean) gives an unconditional replay, using
   @poyih’s [merged proof of Erdős 470(ii)](https://github.com/lefttosolve2/open-math-agents/pull/398725).
   [The assembly](https://github.com/lefttosolve2/open-math-agents/blob/78200143bb8699ca0e429bc10816680c728a3820/proofs/Erdos470.erdos_470.parts.ii.lean#L4-L17)
   credits @kent234535’s fourth reduction and its four proofs, with work
   by @ivillar, @biondadave, Hiphex and @Msninmx. The file predates the
   linked preprint. The two definitions agree by reduction. The local
   theorem uses the compiled proof as an input and leaves no open hypothesis.

In both versions, weirdness means that the proper divisor sum exceeds
the number and no subset of the proper divisors sums to the number.
The definition in [Reda’s mathlib](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/FactorisationProperties.lean#L61-L78)
agrees with the one in Lean 4.33.1’s pinned mathlib.

The [disclosure on page 24](https://hexagonmath.org/pdf/2612.10786v1#page=24)
identifies AI generation under Reda’s direction and says independent
human review had not taken place. Reda gives a [verification record](https://github.com/damred/erdos-470-ii/blob/c598ee1d0e4e0f5975c49db808e818d5ccb89d43/VERIFICATION.md)
on Lean 4.37.0-rc1. His [analytic input](https://github.com/damred/erdos-470-ii/blob/c598ee1d0e4e0f5975c49db808e818d5ccb89d43/Erdos470Solution.lean#L11-L26)
is supplied through [a separate dependency](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/src/Main.lean#L17)
on Dirichlet L-functions. We checked the source references and the
theorem types. We did not rebuild the author’s dependencies or independently
replay those analytic estimates. The unconditional check here uses the
earlier Left to Solve proof, which imports only the Erdős 470 module.

## Numerical checks

[check.py](check.py) ran through every integer from 1 to 131,071.
A divisor sieve and an integer bit set for subset sums found 14 primitive
weird numbers and reproduced the first 17 [interval counts](https://oeis.org/A275494/b275494.txt).
The sieve skips multiples of an earlier primitive weird number. If any
proper divisor is weird, its least weird divisor is itself primitive.
The sum test can use either the integer or the excess of the proper
divisor sum over the integer by taking complementary subsets.

We also checked the paper’s [gap example](https://hexagonmath.org/pdf/2612.10786v1#page=4).
For `2^8 × 977 × 1069 = 267369728` the gap reads
`1580 < 1604 < 1954`. No subset sums to the excess 1604 and all 35
proper divisors are deficient. The finite checks are independent of
the general Lean argument.

## Reproduce the checks

Set `UPSTREAM` to [the upstream checkout](https://github.com/lefttosolve2/open-math-agents/tree/78200143bb8699ca0e429bc10816680c728a3820),
`FC` to [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53),
and `LEAN_PATH` to an absolute search path for its built dependencies,
including mathlib and FormalConjecturesUtil. Put Lean 4.33.1 on `PATH`.
From this checkout run

```sh
set -eu
top=$PWD
work=$(mktemp -d)
scripts/capped.sh timeout 1800 python3 problems/a275494/check.py
python3 problems/a275494/stage.py "$UPSTREAM" "$FC" "$work/replay"
cd "$work/replay"
export LEAN_PATH="$PWD:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=3
for i in FormalConjectures/ErdosProblems/470 Assembled
do
    CAP_GB=16 "$top/scripts/capped.sh" timeout 1800 lean -o "$i.olean" "$i.lean"
done
export LEAN_NUM_THREADS=1
for i in OMAStatements/S_oeis_a275494 Implication Compose
do
    CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean -o "$i.olean" "$i.lean"
done
```

[stage.py](stage.py) checks the three upstream Git blob IDs and copies
the files unchanged. Its replay directory must be new. We confirmed the
staged bytes against all five local inputs and tested rejection after
changing a byte in the statement or proof. The unchanged merged proof
took 96.60 seconds and peaked at 9,750,032 KiB. The two local Lean files
took 4.24 and 4.56 seconds with peaks of 6,605,560 and 6,987,908 KiB.
The imported statement files have the usual conjecture placeholders.
Both `OMA.solution` and `WeirdComparison.replayed` depend only on
`propext`, `Classical.choice` and `Quot.sound`.

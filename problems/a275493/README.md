# A275493 and the powerset convention

[OEIS A275493](https://oeis.org/A275493/internal) counts primitive weird
numbers below powers of two. The [formal question by @scipher888](https://github.com/lefttosolve2/open-math-agents/blob/78200143bb8699ca0e429bc10816680c728a3820/statements/oeis-a275493.lean)
asks whether the set itself is infinite.

[Theorem 1 of the December 29 preprint](https://hexagonmath.org/pdf/2612.10786v1#page=1)
by Damian Reda supplies such numbers for all sufficiently large exponents.
See the [source review](../a275494/README.md) for the disclosure on AI
generation, the independent Lean proof and the original contributors.
[Implication.lean](Implication.lean) checks that membership in the powerset
means precisely inclusion among the proper divisors. Abundance gives the
positivity required in mathlib’s definition of pseudoperfect, even though
the statement itself has no lower bound on the integer.

[Compose.lean](Compose.lean) uses @poyih’s [assembly of Erdős 470(ii)](https://github.com/lefttosolve2/open-math-agents/pull/398725).
Lean 4.33.1 verified `WeirdBelowTwo.replayed` with only the three standard
axioms. The two local checks took 4.20 and 4.65 seconds with peaks of
6,594,308 and 6,987,028 KiB. For the [replay](../a275494/README.md#reproduce-the-checks),
pass `--target a275493` to the staging script and change the statement
module to `OMAStatements/S_oeis_a275493`. The finite sieve also reproduced
the first 18 [counts](https://oeis.org/A275493/b275493.txt) through 14
primitive weird numbers below 131,072.

On December 30 the pending lookup mapped [PR #162975](https://github.com/lefttosolve2/open-math-agents/pull/162975)
to both paths. At commit `1fd8ca16feb2fa6afa8ef3b3377718176a867d89` its
only file was `statements/oeis-a275493.lean`, a second statement. The
[lookup](https://github.com/lefttosolve2/open-math-agents/blob/011feca37e3c082fb1dac4b9c4c77fc737841743/lib/earliest-pr.ts#L16-L24)
can match a title across folders. We confirmed the exact paths, checked
the desk and found no competing proof. The public review register and
[board](https://lefttosolve.com/api/desk/board?problem=oeis-a275493)
agree on report 3396688 at 21:18 UTC. No proof or points were claimed.

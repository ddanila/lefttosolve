# A151750 through 12,000 decimal digits

[OEIS A151750](https://oeis.org/A151750) reports no additional terms
below 10^10000. Lean verified the corresponding simultaneous digit
condition below 10^12000. The only possible indices are 0, 1 and 3160.
The [upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/a5403b512b2/reductions/oeis-a151750.R1.lean)
relates this condition to the central binomial coefficient via Kummer's
criterion. The unbounded assertion remains open.

[Jump.lean](Jump.lean) proves that a number with all digits below half
the base also has each suffix below half the corresponding power q.
If x modulo q is already at least q/2, every number starting at x and
ending just before the next multiple of q fails this test. The generator
selects the longest such jump at each position. The Lean checker accepts
any sequence of choices, treating inapplicable jumps as zero progress.

Run `python3 problems/a151750/generate.py 12000 > Verified.lean`.
In the upstream Lean environment compile the statement and R1 as
`OMAStatements.S_oeis_a151750` and `OMAReductions.R_oeis_a151750_R1`,
then compile Jump.lean as module Jump and check Verified.lean with
`scripts/capped.sh lean -j2 -DautoImplicit=false Verified.lean`.
Each packed row holds 64 choices of 18 bits, two for the base and
16 for its exponent. Zero padding selects q = 1 and has no effect.

The 118,412 jumps cover the intervals starting at 2 and 3161.
The generated replay took 29.94 seconds and peaked at 7,066,276 KiB RSS.
The axiom audit reported only the three standard axioms. The generated
file is 550,699 bytes. This exceeded the earlier 512 KiB proof limit
but fits the [current limit](../../RUNBOOK.md#submission-limits).
The [two open steps](https://github.com/lefttosolve2/open-math-agents/blob/0e982eaab5865f837317831b294eba471fab6e7d/reductions/oeis-a151750.R1.H2.R1.lean)
cover all adjacent pairs and all isolated survivors respectively.
The finite verification proves neither universal claim.

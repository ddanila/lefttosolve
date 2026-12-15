# A292083 — unique prime pairs

For each of the nine [OEIS values](https://oeis.org/A292083), a denominator
prime b fixes the numerator prime a by a = ⌊kb/2⌋. The equality kb = 2a+1
also forces kb to be odd. Thus a table of 2k entries suffices, including
the rejected denominators 0 and 1. The proof checks each positive witness
separately. For k = 227 the unique pair is (20543, 181), and for k = 313
it is (1721, 11).

## Checker experiments

The command was `scripts/capped.sh bash tools/check.sh proofs/oeis-a292083.R1.H2.lean verdict.json`
in the lint checkout with the staged parent. Three checks were stopped
manually. Observed cgroup peaks before stopping were 7,433,842,688 bytes
for direct finite quantification, 7,196,098,560 bytes for a list with
generic primality checks and 4,493,369,344 bytes for trial division with
the positive witnesses still using generic primality checks.

The [checked proof](../../proofs/oeis-a292083.R1.H2.lean) uses
`norm_num` for the positive witnesses and tests possible factors below
314 for the exclusions. Every prime passes the filter, which is all
the soundness argument requires. The official checker accepted it in
24 seconds against [PR #205829](https://github.com/lefttosolve2/open-math-agents/pull/205829)
with reduction blob `c6b904892ec15f5b5b5cb752a1d21f2ac30e6799`.
H1, excluding additional terms, remains open.

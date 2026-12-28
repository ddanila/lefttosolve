# A330076, A330077 and A330078

[GapSum.lean](GapSum.lean) checks the correspondence between the three
catalog statements and the Erdős–Nicolas results in trureturing. For any
finite set it changes a filtered product sum into a nested sum. On ordered
pairs with positive gap, casting natural subtraction to rationals is exact.

The external sources below are pinned to commit
`d89d310fc52b31f6be3359832a1ecf46c7c14159`.

- [Basic](https://github.com/the-omega-institute/trureturing/blob/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5/S3/Arith/Divisors/ErdosNicolas/Basic.lean)
  supplies the definitions from `pairSum` through `Good`, reproduced under a
  local namespace for comparison under the [Apache license](LICENSE.trureturing).
- For A330077 and A330078, `catalog_bound` takes exactly the inequality in
  [Main.erdos_nicolas](https://github.com/the-omega-institute/trureturing/blob/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5/S3/Arith/Divisors/ErdosNicolas/Main.lean).
- For A330076, `catalog_exceptions` uses the stronger conclusion of
  [good_of_finite_certificates](https://github.com/the-omega-institute/trureturing/blob/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5/S3/Arith/Divisors/ErdosNicolas/Classification.lean#L642-L644).
  Its six premises are the same six certificate proofs supplied in Main.
  The bound above 5040 alone would leave the small cases open.

Local verification used Lean 4.33.1 with Mathlib and both implicit modes
disabled. All three axiom reports contain only propext, Classical.choice
and Quot.sound. The two catalog implications are conditional. The external
proof was inspected at source level, not rebuilt. It uses Lean 4.35.0.
Its [Data directory](https://github.com/the-omega-institute/trureturing/tree/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5/S3/Arith/Divisors/ErdosNicolas/Data)
alone has 91 entries totaling 2,593,420 bytes, above the
[1,850 KiB proof limit](../../RUNBOOK.md#submission-limits).
This measures the published representation only. The
external modules are unavailable in the submission environment. Revisit
if upstream accepts the library or a compact independent certificate emerges.

## Direct proof of the fourteen A330076 exceptions

[H2](../../proofs/oeis-a330076.R1.H2.lean) checks each strict inequality
by kernel evaluation of the catalog definition. It uses no external
certificates. For example, 5040 has 60 divisors, and the sum over their
1,770 ordered pairs with increasing entries exceeds 60. The other
inclusion, H1, still needs a proof excluding all further exceptions.

The stock checker accepted H2 in 27 seconds against the exact reduction
from [PR #205829](https://github.com/lefttosolve2/open-math-agents/pull/205829),
Git blob `9fb4ed91dce8b1aaf62c4fd09b3ed44cf7f1c1f3`. Recheck the
parent and competing work before filing when the child becomes available.

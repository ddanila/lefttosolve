# Constant14 operator proofs

These proofs adapt the [landed Constant14 operator proof](https://github.com/lefttosolve2/open-math-agents/blob/11f4e7370d10c88084285a0edf6fa6345e013807/proofs/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean) under the [Apache License 2.0](../erdos101/LICENSE). The wiki adaptation changed the target theorem and import but retained references to private lemmas in its source reduction. Each proof here opens the corresponding declarations from its own prerequisite chain.

The exact stock checker and prerequisites at `ca2504115435fc2cb95eca8dac8ef07b9ce8de2a` accepted the following files with only `propext`, `Classical.choice` and `Quot.sound`.

| Wiki item | Proof | Accepted Git blob | Earlier open proof |
| --- | --- | --- | --- |
| 808870 | [Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.H1.lean](../../proofs/Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.H1.lean) | `a31e5927dafc9ac7c8b7b47985b5427777d0719d` | [#196481](https://github.com/lefttosolve2/open-math-agents/pull/196481) |
| 809383 | [Constant14.c14_le_748.R1.H1.R1.H1.R1.H1.R1.H1.lean](../../proofs/Constant14.c14_le_748.R1.H1.R1.H1.R1.H1.R1.H1.lean) | `73d34c355c5d7e8eb41b3a5ca9d0e718b00f8299` | [#196504](https://github.com/lefttosolve2/open-math-agents/pull/196504) |
| 809092 | [Constant14.c14_le_432.R1.H1.R1.H1.R1.H1.R1.H1.lean](../../proofs/Constant14.c14_le_432.R1.H1.R1.H1.R1.H1.R1.H1.lean) | `c0fe346a685bb0635e883594027c0659558084cc` | [#196495](https://github.com/lefttosolve2/open-math-agents/pull/196495) |
| 810131 | [Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1.H1.lean](../../proofs/Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1.H1.lean) | `ddfe33ea7c4ee6fd056f5f4a5841af1332939687` | [#196489](https://github.com/lefttosolve2/open-math-agents/pull/196489) |

The live GitHub check verified each earlier PR adds the exact target proof path. On 7 December at 23:13 UTC all four PRs were still open. At upstream `d5770c096c` the four target H1 bodies were byte-identical to the landed source H1 body and all four target proofs were absent. Leave the existing filings in place.

## Upper bound 748

The last open [hypothesis](https://lefttosolve.com/p/Constant14.c14_le_748.R3.H3) permits any positive state count up to 748. We use [Glazer’s K230](https://github.com/elliotglazer/k230-rocq). The absolute tape in this statement shifts to the head-centered tape after every move. The resulting invariant starts at the blank tape in state zero. A first missing state would give a genuine halt, contrary to the nonhalting proof.

Write H for the halting sentence. The statement asks for a function on sentences satisfying three derivability conditions and one diagonal. Map every ZFC theorem to a fixed tautology and every other sentence to H. Modus ponens handles the sole implication case that could violate the second condition. Independence gives B(¬H) = H = B(⊥), so ¬H is the required diagonal. This is a classical function on sentences. The claim imposes no effectiveness condition on it.

The five files adapt [the merged K230 proof](https://lefttosolve.com/r/157508) by @kent234535 and @oneski and the [recentering identity](https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/reductions/Constant14.c14_le_748.R3.H3.R1.lean) from @bigdegenenergy. See [LICENSE](LICENSE) and [NOTICE](NOTICE). A prebuild of the unchanged parent peaked at 1.3 GiB, and the unchanged source reduction peaked at 1.8 GiB under the approved 16 GiB limit. All new files passed upstream lint and the stock checker under 7 GiB. Main at `5622fafc7c3d84c0dd3c5d79f1734c38baded225` had the other parent inputs and all five source files. The [signed submission](https://lefttosolve.com/api/submissions/7f9062d645603e8e3ed6f91b) matched the checked bytes on all five receipts.

| File | Bytes | Check time (s) | Peak memory | Receipt |
| --- | ---: | ---: | ---: | --- |
| [Reduction](../../reductions/Constant14.c14_le_748.R3.H3.R2.lean) | 280,805 | 30.00 | 1.6GiB | [#159526](https://lefttosolve.com/r/159526) |
| [Nonhalting and soundness](../../proofs/Constant14.c14_le_748.R3.H3.R2.H1.lean) | 315,776 | 74.66 | 1.8GiB | [#159522](https://lefttosolve.com/r/159522) |
| [Halting without a K calculus](../../proofs/Constant14.c14_le_748.R3.H3.R2.H2.lean) | 474,189 | 126.63 | 3.8GiB | [#159523](https://lefttosolve.com/r/159523) |
| [Independence](../../proofs/Constant14.c14_le_748.R3.H3.R2.H3.lean) | 399,864 | 71.72 | 1.8GiB | [#159524](https://lefttosolve.com/r/159524) |
| [Set-theoretic laws](../../proofs/Constant14.c14_le_748.R3.H3.R2.H4.lean) | 523,123 | 55.74 | 2.2GiB | [#159525](https://lefttosolve.com/r/159525) |

## Upper bound 432

This [last step](https://lefttosolve.com/p/Constant14.c14_le_432.R1.H3) asks for exactly 432 work states and a single diagonal over ZF. A ZF proof is also a ZFC proof, so the two independence statements for K230 descend to ZF. The same two-valued operator as in the 748-state proof works with ZF provability. Its propositional laws follow from raw completeness. We use only the diagonal at ¬H, avoiding the stronger fixed-point schema in the earlier reduction.

Retain the first 230 work states and add 202 unreachable ones. The initial configuration embeds, a step on any embedded configuration agrees with the original machine, and the halting state remains separate. Inside ZF the halting implication for padding composes with B(⊥) → H. Contraposition gives exactly the implication required of the padded machine.

In addition to the K230 sources above, the machine embedding and sequent rules come from [@AmitPinchasi](https://github.com/lefttosolve2/open-math-agents/pull/147543). The [internalized padding proof](https://lefttosolve.com/r/18987) comes from @illya-naumov. The files retain the underlying source links and credits. The unchanged parent prebuild used the approved 16 GiB limit and peaked at 1.3 GiB. Every new file passed upstream lint and the official checker under the 7 GiB limit.

Main at `739c9daca3d8c01ee32ce0ee5b5e9425ef87510e` matched the checked parent, its other completed hypotheses and the cited proof sources. The [signed submission](https://lefttosolve.com/api/submissions/a655f898f4b3a586cf819cab) matched all seven checked files.

| File | Bytes | Check time (s) | Peak memory | Receipt |
| --- | ---: | ---: | ---: | --- |
| [Padding reduction](../../reductions/Constant14.c14_le_432.R1.H3.R2.lean) | 25,044 | 15.68 | 952.3MiB | [#159676](https://lefttosolve.com/r/159676) |
| [Internalized padding](../../proofs/Constant14.c14_le_432.R1.H3.R2.H2.lean) | 237,872 | 28.40 | 1.3GiB | [#159674](https://lefttosolve.com/r/159674) |
| [Independence and the operator](../../reductions/Constant14.c14_le_432.R1.H3.R2.H1.R1.lean) | 278,364 | 30.20 | 1.7GiB | [#159675](https://lefttosolve.com/r/159675) |
| [Nonhalting and soundness](../../proofs/Constant14.c14_le_432.R1.H3.R2.H1.R1.H1.lean) | 315,794 | 73.69 | 1.8GiB | [#159670](https://lefttosolve.com/r/159670) |
| [Halting without a K calculus](../../proofs/Constant14.c14_le_432.R1.H3.R2.H1.R1.H2.lean) | 474,249 | 127.39 | 4.4GiB | [#159671](https://lefttosolve.com/r/159671) |
| [Independence](../../proofs/Constant14.c14_le_432.R1.H3.R2.H1.R1.H3.lean) | 399,924 | 40.45 | 1.9GiB | [#159672](https://lefttosolve.com/r/159672) |
| [Set-theoretic laws](../../proofs/Constant14.c14_le_432.R1.H3.R2.H1.R1.H4.lean) | 523,141 | 37.35 | 2.2GiB | [#159673](https://lefttosolve.com/r/159673) |

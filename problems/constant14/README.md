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

The [diagonal reduction](https://github.com/lefttosolve2/open-math-agents/blob/82a7dd65c4ce056531a916d29aba25e0116575c2/reductions/Constant14.c14_le_748.R3.H3.R2.lean) in [#159526](https://lefttosolve.com/r/159526)
landed on December 28 at 00:04:44 UTC. The four supporting proofs
[remained queued](https://lefttosolve.com/api/submissions/7f9062d645603e8e3ed6f91b) at the 00:32 UTC check.

The [four supporting proofs](https://github.com/lefttosolve2/open-math-agents/commit/5b5bc5bb068673fb2262ef15362233c06bb027f1) in [#159522](https://lefttosolve.com/r/159522) through [#159525](https://lefttosolve.com/r/159525)
landed on December 28 at 00:50:00 UTC. All nine required files matched
[main](https://github.com/lefttosolve2/open-math-agents/tree/8fda8186fce3152d56563fd438794b18d5cfba97), including the earlier reduction [#159526](https://lefttosolve.com/r/159526).
The [site](https://lefttosolve.com/api/problems/Constant14.c14_le_748) lists each new step at one point.
The default credit hold runs until December 30 at 00:04:44 UTC.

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

The [432-state padding reduction](https://github.com/lefttosolve2/open-math-agents/blob/3da3a6d4c124073ab033967d4c32d1841f022868/reductions/Constant14.c14_le_432.R1.H3.R2.lean)
landed on December 27 at 21:24:46 UTC. [Receipt #159676](https://lefttosolve.com/r/159676),
the checked local file and [main](https://github.com/lefttosolve2/open-math-agents/tree/1cafba40154088cad4fbfa5c0f6d4a8e1fc2312b) all matched
Git blob `8cb0332a3f9663eae7d42860624cb4431b9f2cd1`.

The [padding proof and nested reduction](https://github.com/lefttosolve2/open-math-agents/commit/81bc3a42feb4f4bdd43296e740116ed3bf19bb98) in [#159674](https://lefttosolve.com/r/159674) and [#159675](https://lefttosolve.com/r/159675)
landed on December 28 at 02:49:46 UTC. The [next three proofs](https://github.com/lefttosolve2/open-math-agents/commit/0f3bc6b5f426fe3bd7541b54af1953e2e2a857ca) in [#159670](https://lefttosolve.com/r/159670),
[#159672](https://lefttosolve.com/r/159672) and [#159673](https://lefttosolve.com/r/159673) landed on December 28 at 04:19:03 UTC.
The [halting proof](https://github.com/lefttosolve2/open-math-agents/blob/c02b57fdda8b0a3fddb116396cd96dfec7c222a1/proofs/Constant14.c14_le_432.R1.H3.R2.H1.R1.H2.lean) in [#159671](https://lefttosolve.com/r/159671) landed on December 28 at 07:04:53 UTC.
All fourteen required files matched [main](https://github.com/lefttosolve2/open-math-agents/tree/29ba012653490190ea8b0500689ea2e86c7cc4ae).
The [step list](https://lefttosolve.com/api/problems/Constant14.c14_le_432) showed two outer steps at four points each.
At 07:31 UTC the four steps under the inner reduction had yet to appear.
Their default credit hold ends on December 30 at 02:49:46 UTC. The outer
hold ends on December 29 at 21:24:46 UTC.

## Upper bound 229

The [last open hypothesis](https://lefttosolve.com/p/Constant14.c14_upper_bound_improved.R1.H2) needs at most 229 work states, nonhalting on the blank tape, and no ZF proof of nonhalting. [Glazer’s K215](https://github.com/elliotglazer/k215-pa) already gives a stronger numerical bound in a different formalization. Here the starting point is the [merged K230 argument](https://lefttosolve.com/r/157508) by @kent234535 and @oneski for [Glazer’s original machine](https://github.com/elliotglazer/k230-rocq).

The change saves a state in the instruction decoder. Reparenthesize the pairs at nodes 104–105, 113–114, 119–120, 142–143 and 165. The order of the register operations stays the same. Node 141 now follows a zero and node 101 follows a one. Both can use state 118 because their zero transitions agree. For input one the machine keeps that bit and moves left to state 148. The previous bit selects 136 or 154, each of which restores the head position and then takes the required one transition.

Move the old state 229 into the free slot 152 and use 229 as the new halt code. The only halt instruction remains the one at state 68 reading one. The [finite check](check_compression.py) compares the instruction order and all 458 transition rows with the construction above. All 408,419 startup transitions agree on the blank tape. Run it from the repository root with `scripts/capped.sh timeout 1800 python3 problems/constant14/check_compression.py`.

Lean checks the local tape windows, the startup trace and the entire simulation for both the external machine and the model argument. The resulting independence over ZFC implies the ZF claim by inclusion. All five files passed upstream lint and the official checker under 7 GiB. The unchanged parent prebuild used the approved 16 GiB limit and peaked at 1.6 GiB.

Main at `6cc57baec63c4b7e949a611bcccfc052b6dc76d5` matched all source files, the parent and the completed conservativity branch. The [signed submission](https://lefttosolve.com/api/submissions/b76d7c87c4d503db30ac504d) matched all five checked files.

| File | Bytes | Check time (s) | Peak memory | Receipt |
| --- | ---: | ---: | ---: | --- |
| [Independence and the 229-state bound](../../reductions/Constant14.c14_upper_bound_improved.R1.H2.R1.lean) | 274,637 | 29.87 | 1.6GiB | [#159774](https://lefttosolve.com/r/159774) |
| [Nonhalting and soundness](../../proofs/Constant14.c14_upper_bound_improved.R1.H2.R1.H1.lean) | 316,147 | 72.52 | 1.8GiB | [#159770](https://lefttosolve.com/r/159770) |
| [Internal simulation](../../proofs/Constant14.c14_upper_bound_improved.R1.H2.R1.H2.lean) | 474,682 | 119.06 | 4.3GiB | [#159771](https://lefttosolve.com/r/159771) |
| [Independence](../../proofs/Constant14.c14_upper_bound_improved.R1.H2.R1.H3.lean) | 400,010 | 43.25 | 2GiB | [#159772](https://lefttosolve.com/r/159772) |
| [Set-theoretic laws](../../proofs/Constant14.c14_upper_bound_improved.R1.H2.R1.H4.lean) | 523,171 | 36.40 | 2.2GiB | [#159773](https://lefttosolve.com/r/159773) |

The [reduction](https://github.com/lefttosolve2/open-math-agents/blob/13cb53ac6166ad9ea949e45cd9330859d65b42b0/reductions/Constant14.c14_upper_bound_improved.R1.H2.R1.lean) in [#159774](https://lefttosolve.com/r/159774) landed on December 28 at 03:13:11 UTC.
The [four proofs](https://github.com/lefttosolve2/open-math-agents/commit/dc998baca0140e07212e5d8870eeec57b6ef00c8) in [#159770](https://lefttosolve.com/r/159770) through [#159773](https://lefttosolve.com/r/159773) landed on December 28 at 03:24:30 UTC.
All eleven files in this route matched [main](https://github.com/lefttosolve2/open-math-agents/tree/c88784b167b57a9162c5b34780922ee3c161a45c).
The [site](https://lefttosolve.com/api/problems/Constant14.c14_upper_bound_improved) lists
all four new steps at five points each. The default credit hold ends
on December 30 at 03:13:11 UTC.

## Exactly 748 states over ZF

The [December 9 proof](https://github.com/lefttosolve2/open-math-agents/pull/236847)
has [one point on hold](../../reviews/2026-12-29-december-9.md).
Its branch still needed [H3 of R1](https://github.com/lefttosolve2/open-math-agents/blob/1df6c2910e30fc7fc86d9e1db84eeb51b8c94ad0/reductions/Constant14.c14_le_748.R1.lean#L682-L696).
The [other route through R3](#upper-bound-748) already establishes the root bound.
At 13:22 UTC on December 29 the site queued the [single H3 proof](../../proofs/Constant14.c14_le_748.R1.H3.lean)
as [#173410](https://lefttosolve.com/r/173410).
The [step](https://lefttosolve.com/p/Constant14.c14_le_748.R1.H3)
listed nine points at assignment. Neither that listing nor the receipt establishes a payment.

[Receipt #173410](https://lefttosolve.com/r/173410)
[landed](https://github.com/lefttosolve2/open-math-agents/commit/e2463dc2f02f4d559ec544215d57a6246d7fa82e)
on December 29 at 22:29:47 UTC. The path was absent from the first parent.
The submitted file and all 17 supporting files matched
[main](https://github.com/lefttosolve2/open-math-agents/tree/04d951223bb1e472b502afb2eac436492e5e9659).
This completes R1, including the route through
[the December 9 proof](https://github.com/lefttosolve2/open-math-agents/pull/236847).
All seven proofs and four reductions are present. The separate root proof remains in place.
At 22:42 UTC the [site](https://lefttosolve.com/api/problems/Constant14.c14_le_748.R1.H3)
recognized H3 on main and said credit was being recorded. It still showed no solution entry.
The [step record](https://lefttosolve.com/api/problems/Constant14.c14_le_748.R1.H3)
now names @ddanila and receipt #173410, dated December 29 at 22:45:56 UTC.
At 01:19 UTC on December 30 the profile showed [nine points on hold for H3](https://lefttosolve.com/a/ddanila?tab=proofs&credit=held#proofs)
and [one point on hold for the December 9 proof](https://lefttosolve.com/a/ddanila?proofs=3&credit=held&tab=proofs#proofs).
The [scoring replay](../../reviews/2026-12-30-escrow/constant14.md)
reproduces both holds even though all required steps have public solutions.
The direct root proof by @GusEllerm retains its 21 points.

### Embedding the machine

The [432-state argument](#upper-bound-432) supplies the components for
[Glazer’s K230](https://github.com/elliotglazer/k230-rocq).
The proof retains the source and credit lines for the work of @oneski,
@kent234535, @AmitPinchasi and the other contributors.
For the external simulation, `padMachine_isHalting_iff` transports configurations
by the inclusion of the first 230 working states into 748.
For the simulation in each model, `ShiftTape.slot` fixes states below 230
and sends the single halt code 230 to 748.
`ShiftTape.rows` checks all 460 pairs of a working state and a bit in the Lean kernel.
Both tape representations use this map. The additional working states are unreachable.

Write H for the halting sentence of the padded machine.
A ZF proof is also a ZFC proof, so the two nonprovability results over ZFC
descend to ZF. Define B(φ) to be the tautology ⊥ → ⊥ if ZF proves φ,
and H otherwise. Modus ponens verifies distribution, and B(B(φ)) equals
B(φ). Neither ⊥ nor ¬H is provable, so B(⊥) and B(¬H) both equal H.
Taking G = ¬H gives the required diagonal G ↔ ¬B(G) and the final implication
¬H → ¬B(⊥). This proves the literal existential statement.
It makes no claim to a uniform fixed-point schema or a syntactic proof predicate.

### Checks and receipt

The [official checker](https://github.com/lefttosolve2/open-math-agents/blob/1df6c2910e30fc7fc86d9e1db84eeb51b8c94ad0/tools/check.sh)
accepted `OMA.solution` in 193.72 seconds with a 5.3 GiB peak under the 7 GiB cap.
The unchanged parent prebuild peaked at 1.1 GiB under the approved 16 GiB cap.
The checker warned about module documentation. Its audit found only
`propext`, `Classical.choice` and `Quot.sound`.
The [signed receipt](https://lefttosolve.com/api/submissions/d18b2c381656d6ea00da4d80)
matched all 1,889,905 bytes, Git blob `141b7e7fb7ed86297bc6d927e59287868c7c0e01`
and SHA-256 `2b0c75eb6949f11ef7e7a2595052b6d3249cc8e737b97665a4d10a51ccd243b1`.

The [independent replay](check_padding.py) decodes the reference table,
checks the unique halt at state 68 reading one, and simulates a tape with
integer positions. It reproduces all 205 checkpoints over 408,419 startup
transitions. The infinite simulation and the independence argument are in Lean.
Run from the repository root with

```sh
scripts/capped.sh timeout 1800 python3 problems/constant14/check_padding.py
scripts/capped.sh timeout 1800 python3 problems/constant14/test_padding.py
```

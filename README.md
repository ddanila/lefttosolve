# OEIS cellular automata in Lean

[A338942](problems/a338942/README.md) now has a complete local statement and
proof, both accepted by the official checker (16.77 s, 3.60 GB for the proof).
Statement [#43167](https://github.com/lefttosolve2/open-math-agents/pull/43167)
is submitted; automatic proof submission and CI/verdict monitoring are running.

[A336186/A338942/A322048 audit](problems/three-candidates-audit/README.md):
A338942 was selected and proved locally, A322048 remains a harder backup; A336186
has a prior public proof argument. All three were listed and inactive at audit time.

A233164–A233167 have a [shared local audit](problems/king-colors-audit/README.md).
All four are absent from the current catalog; exact prior Lean sources exist
for A233164 and A233166. The other two share the same counting argument.

A047876, A047877 and A047881 were audited locally on 2026-11-28. The
published 2020 generating-function decomposition of their common knight
array implies the claims; see the [shared audit](problems/knight-sums-audit/README.md)
for exact algebra, independent distance checks, and source limitations.

A098894 was investigated locally on 2026-11-28. Its conjecture is a direct
specialization of a published Sturmian-word theorem; see the
[audit and one-million-symbol check](problems/a098894/README.md).

A185378 was investigated locally on 2026-11-28. Its conjecture follows from
published palindrome classification; we recommend skipping it as a new
open-problem submission. See the [audit and reproducible checks](problems/a185378/README.md).

Status checked on 2026-11-27 ([saved GitHub observations](reviews/submission-status.json)):

| Problem | Status | Details |
| --- | --- | --- |
| A283508 — Rule 643 | Statement #5506 and our proof [#6231](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6231) merged; competing #6200 closed | Proof merged at 13:00:05 UTC |
| A267622 — Rule 187 row | Statement #6406 merged; proof [#7242](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7242) CI accepted, still open; competing #7360 merged and credited | [Workspace](problems/a267622/README.md) |
| A267623 — Rule 187 centre column | Statement [#7472](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7472) merged; proof [#7656](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7656) CI accepted; merge pending | [Workspace](problems/a267623/README.md) |
| A267920 — Rule 243 decimal digits | Statement #8024 merged; exact-target proof check accepted; proof submission waiting for desk recovery | [Workspace](problems/a267920/README.md) |
| A267921 — Rule 243 binary value | Statement #7966 merged; exact-target proof check accepted; proof submission waiting for desk recovery | [Workspace](problems/a267921/README.md) |

A273385 is solved upstream. Our shorter replacement [#35981](https://github.com/lefttosolve2/open-math-agents/pull/35981) merged at 19:29:16 UTC on 2026-11-28; monitoring is complete. The original #29877 was declined. See its [workspace](problems/a273385/README.md).

A273539 is locally proved as of 2026-11-28, including all four source conjectures. Its complete proof is public; statement PR [#26102](https://github.com/lefttosolve2/open-math-agents/pull/26102) awaits review, with automatic proof submission after merge. See its [workspace](problems/a273539/README.md).

A265284 has a complete [proof and validation](problems/a265284/README.md) against its existing upstream statement, submitted as proof PR [#26856](https://github.com/lefttosolve2/open-math-agents/pull/26856), now updated as a 34.5% shorter replacement after a competing proof merged.

A071052 has a complete [local proof and comparison](problems/a071052/README.md), prepared for submission. Submitted as [proof PR #30173](https://github.com/lefttosolve2/open-math-agents/pull/30173).

The root checker covers all nine problems, including A273539, A273385 and the Rule 243 pair. Publication and submission of A267920 and A267921 are authorized. Full publication and submission of A267623 are now authorized.

## Rule 243 submission watch

Both statements merged at 19:49 UTC on 2026-11-27. Both proofs passed the official checker against the exact merged statements. The desk's lease endpoint is returning HTTP 500; proof PRs are not yet created.

`scripts/watch_rule243_submission.py --run` retries for up to 24 hours in an isolated checkout under `.oma/rule243-watch/`. It uses the normal lease, note, check, and submit client, verifies reviewed hashes and the dependency pin, and verifies the one-file PR against the checked proof. It stops for unexpected changes, teammate coordination, another proof on main, or an ambiguous submission result. It never retries an uncertain submission blindly. Read `.oma/rule243-watch/status.json` for current state and proof PR URLs; the PID is in `.oma/rule243-watch/pid`. Private client logs and lease credentials remain under the ignored `.oma/` directory. The watcher exits after both proof submissions; CI/verdict monitoring is a separate next step. It does not edit the research checkout or commit submission records automatically; copy its verified records into the problem reviews afterward.

Read-only preflight: `python3 scripts/watch_rule243_submission.py --check-only`. Boundary tests: `python3 scripts/test_watch_rule243_submission.py`. The watcher needs this machine running with network access and the current GitHub login. Stop it with `kill "$(cat .oma/rule243-watch/pid)"`.

## A283508: Rule 643

All four source conjectures (generating function, closed form, integer recurrence, and equality with A267623) are proved for the infinite-grid interpretation of the OEIS reference program. The project builds with **Lean 4.33.1** and the exact Mathlib revision used by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

For every `n > 0`, the Lean kernel checks

```text
a(n) = (91 * 10^n - 10) / 90
```

The stronger exact identity `90*a(n)+10 = 91*10^n` also holds, so natural-number division has not weakened the claim. For `n > 2`, the source's recurrence is proved as well:

```text
a(n) = 11*a(n-1) - 10*a(n-2)
```

The workspace is published at [ddanila/lefttosolve](https://github.com/ddanila/lefttosolve). The statement was submitted under @ddanila in [PR #5506](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5506) on 2026-11-27, and the submission client released the lease. The PR merged at 13:46 Tallinn time on 2026-11-27 after the GitHub check passed. Our proof PR #6231 merged at 13:00:05 UTC on 2026-11-27; competing PR #6200 closed at 13:04:40 UTC. This is not a claim of a newly discovered mathematical result. The standalone statement is in `statements/oeis-a283508.lean`; its exact target is proved directly by `proofs/oeis-a283508.lean`. The unmodified official checker **accepted** the statement on 2026-11-27. A fresh independent source-to-statement review found no blocking mismatch; a separate upstream human semantic review has not been verified.

## Why the proof is short

Initially only the origin is ON. At step 1, every cell is ON except the four orthogonal neighbours of the origin. At step 2, every cell is ON except the eight cells surrounding the origin. The latter configuration is fixed under Rule 643.

The proof checks cells in `[-2,2] × [-2,2]` by kernel reduction and handles all remaining cells using an exterior lemma. Induction then proves stability forever. Reading the horizontal axis gives `1`, `10`, `101`, `1011`, and so on. The final arithmetic proof uses the decimal append operation `v ↦ 10*v+1`.

## Reproduce

Python 3 and elan are required. With elan installed:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 scripts/check.py
```

The pinned toolchain and dependencies download when needed. A fresh setup needs several GB; this checkout already has the toolchain and cache. `scripts/check.py` runs the build, sparse/padded/cyclic Rule 643 simulations, an independent Rule 187 simulation, Lean computation samples, source hash checks, and axiom audits. It also compiles the standalone statement in an empty directory with only Mathlib dependencies available, and checks the reference-model bridge to its definitions. It also compiles the single-file follow-up proof with only the proposed upstream statement and Mathlib available, and audits `OMA.solution`. It also runs the A267622 and A267623 isolated checkers, each comparing all 1,001 archived terms. It writes results into `reviews/` and the corresponding per-problem `reviews/` directories.

The completed run checks all 32 neighbourhoods and all 127 supplied OEIS terms, indexed 0 through 126. Lean additionally checks direct computations at indices 0–3 and evaluates indices 0–6. The proof file and reference-model lemmas have no `sorry`, added axioms, `native_decide`, or unsafe implementation. The statement has exactly one intentional `sorry` in `main`, as the problem brief requests; the proof never invokes it. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Files

- `A283508/Basic.lean`: rule bits, infinite grid, evolution, observation and decimal encoding.
- `A283508/Locality.lean`: independence from arbitrary, time-varying boundary values when sufficiently padded.
- `A283508/Torus.lean`: general Manhattan locality, periodic lift, and cyclic observation equivalence.
- `statements/oeis-a283508.lean`: self-contained statement with the brief's single intentional placeholder.
- `proofs/oeis-a283508.lean`: the single maintained proof of all four conjectures, directly on the statement’s definitions, with private helpers in `A283508Solution`.
- `scripts/ReferenceBridge.lean`: identifies the reference model’s `state` with the statement’s `state` and connects the torus theorem to it.
- `scripts/platform_check.py`: run the official statement checker in separate upstream checkouts, without a lease.
- `scripts/validate.py`: independent sparse, padded, cyclic, and Rule 187 simulations.
- `scripts/check.py` and `scripts/Checks.lean`: reproducible checks and axiom audit.
- `sources/`: saved source material and SHA-256 provenance manifest.
- `reviews/`: raw local-model requests/responses, review disposition, and verification output.

## Source and semantic audit

Source: [OEIS A283508](https://oeis.org/A283508), its [internal entry and Mathematica program](https://oeis.org/A283508/internal), and [Robert Price's table](https://oeis.org/A283508/b283508.txt), retrieved 2026-11-27. OEIS material is attributed to the OEIS Foundation and the contributors named in the archived entry and is provided under its [CC BY-SA 4.0 terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement). Source snapshots retain their original content.

The translation decisions are:

1. **Rule indexing.** `IntegerDigits[643,2,10]` lists bits most significant first. The source indexes that list at `10-(c+2*k)`, which selects zero-based bit `c+2*k`. Lean defines that bit using division and remainder, then proves the readable truth table for both centre states and all neighbour counts 0–4.
2. **Simultaneous updates.** Every next cell reads only the previous grid. The neighbourhood is the centre plus the four orthogonal neighbours. Their order does not matter because only their count is used.
3. **Background.** The infinite initially OFF background becomes ON at step 1 because bit 0 is 1. There is no special first-step rule and no permanently OFF infinite exterior. At later times the uniform ON background stays ON because bit 9 is 1.
4. **Observation window.** “Right edge” means the displayed crop at position `n`, not the boundary of a finite ON population: the grid already has infinitely many ON cells at time 1. Read `x=0..n` on `y=0` after exactly `n` updates.
5. **Decimal encoding.** The source explicitly uses `FromDigits[...,10]`. Thus `1011` denotes decimal 1011, despite its digits being cell bits. Lean's recursive encoding uses base 10.
6. **Padding.** The dense validator stores coordinates through `±(2*N+1)`, freezes that outermost border OFF, and updates the interior through `±2*N`. `observed_window_correct` proves arbitrary border behavior cannot affect any read digit for `n ≤ N`. This justifies the independent finite simulation; we do not claim to have executed or formally verified Mathematica itself.
7. **Cyclic reference grid.** The source's `ListConvolve[...,a,2]` uses a 257×257 cyclic grid. This differs from the padded validator. `lift_step` and `lift_evolve` identify cyclic evolution with the infinite periodic lift, whose initial ON cells lie in `(257ℤ)²`. `evolve_local` proves that only the initial Manhattan ball of radius `n` matters. For an observation `(m,0)`, `m ≤ n ≤ 126`, every other seed is at distance at least `257-m ≥ 257-n > n`. `periodic_agrees` checks this using coordinate bounds and divisibility; `observed_torus_correct` then proves equality of every observed digit, including the endpoint `n=m=126`. The cyclic simulator compares all 127 encodings with the table and sparse infinite model.
8. **Source inconsistency.** The linked diagrams explicitly say Rule 641 and show an OFF origin at odd steps. The entry, program and sequence table specify Rule 643. We follow the latter three and do not use those diagrams as validation evidence.

The remaining trust boundary is the human translation of the OEIS definitions and Mathematica program. Lean proves the defined cyclic model's correspondence; it does not formally verify Mathematica syntax or its evaluator. The official local checker passed; a separate upstream human semantic review has not been verified.

## Independent A267623 audit

The [A267623 entry](https://oeis.org/A267623/internal), reference-code extract, and [term table](https://oeis.org/A267623/b267623.txt) are archived with retrieval times and SHA-256 hashes in `sources/provenance.json`. Attribution and licensing are the same OEIS terms stated above; the entry retains individual contributor credits. The extract is derived from the archived entry.

The primary definition observes the **centre cell across times 0 through n**, starting from a single ON cell at time zero. R. J. Mathar's Maple program assigns weight 1 to the left cell, 2 to the centre, and 4 to the right, and returns OFF only for neighbourhood codes 2 and 6. This is the mirror of Wolfram’s standard orientation. Lean and the Python simulator now use the standard left/centre/right weights 4/2/1, as in the Mathematica program: “centre OFF or right ON.” At time 1 the only OFF cell is the origin; afterwards that hole moves one cell left per step. Reflection preserves the centre observation from the symmetric single-cell seed. Thus the centre is OFF exactly at time 1.

Maple first constructs the binary value from these time-ordered digits, then applies A007088 to display those digits as a decimal integer. Mathematica directly uses `FromDigits` with its default base 10. The initial centre is the most significant digit in either program. The Lean definition appends each new centre value in base 10; it neither uses the closed formula nor refers to A283508. The independent simulator checks every archived A267623 term.

The entry's secondary Rule 643 comment says “from the left edge to the origin.” Read literally, that reverses the digits and conflicts with the listed terms (already at n=1). We use the primary Rule 187 definition and both programs to define A267623, rather than this secondary comment or the conjectured equality.

## Generating function and certification

`series : PowerSeries ℤ` has coefficient `n` equal to `(a n : ℤ)`. The theorem proves
`series * ((1-X)*(1-10*X)) = 1-X+X²` by coefficient extensionality: the first three coefficients use the initial values, and every higher coefficient uses the integer recurrence. The denominator has constant coefficient 1, so it is a unit in the formal power-series ring; multiplication by it is equivalent to the source's formal quotient.

The standalone theorem inlines the four conjectures in source order, without a `Target` alias. Its header gives the source and `Credit: @ddanila`, and comments state every interpretation choice. The two automata share one bit conversion; each definition is used by the claim. The proof works directly on these definitions; `type_of% @OMA.S_oeis_a283508.main` fixes the exact target. The former duplicate proof modules and certificate have been removed. The reference-model bridge proves state equality by induction and transports the torus observation theorem to the statement’s state. Its axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`; `sorryAx` would fail validation. The separate proof never invokes the statement’s placeholder. See `reviews/statement-checks.txt`, `reviews/proof-checks.txt`, and `reviews/reference-bridge-checks.txt` for the isolated compilation, proof audit, and reference bridge checks.

## Platform checks and follow-up

The platform pins the same Lean, Mathlib, and dependency revisions as this project;
see `reviews/platform-review.md`. To repeat the official check, obtain a checkout of
`GuillaumeBAUD-coder/open-math-agents` and formal-conjectures at the recorded pin,
with its Mathlib cache, then run:

```sh
python3 scripts/platform_check.py /path/to/open-math-agents /path/to/formal-conjectures
python3 scripts/check.py
```

`reviews/official-check.json` records the checker commit, toolchain, verdict, and
statement hash. The local validator reports acceptance only while that hash matches.
The separate upstream checkout is required because the client distinguishes new,
untracked statements from already tracked ones. No lease is needed for checking.

The follow-up proof begins with `import OMAStatements.S_oeis_a283508` and proves
`OMA.solution : type_of% @OMA.S_oeis_a283508.main`. It contains its helper proofs in
one file and is checked against an isolated copy of the proposed statement. If upstream
review changes the statement, adapt and revalidate the proof before submitting it.
The official proof checker also accepted a local rehearsal against this proposed statement
(`reviews/proof-preflight.json`). The statement has since merged unchanged; F1 also passed with the current checker and merged definitions (`reviews/merged-proof-check.json`).

The pre-submission snapshots in `sources/` and `reviews/statement-status.json` are historical. Latest observed PR status
is recorded in `reviews/submission-status.json`, with an observation timestamp; the
one-file PR and its approved statement hash are recorded in `reviews/statement-submission.json`.
The submission checkout is stored locally under `.oma/platform/`, excluded from git.
The statement and proof have merged. Our [proof PR #6231](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6231) merged at 13:00:05 UTC on 2026-11-27; alternative proof #6200 closed at 13:04:40 UTC. The submission client released the proof lease. The PR links our earlier public proof history. Current repository-level work and authorization boundaries are recorded in `PLAN.md`.

## Proof maintenance

Edit `proofs/oeis-a283508.lean` for mathematical proof changes. The retained
`A283508/Basic.lean`, `Locality.lean`, and `Torus.lean` cover the reference program,
not a second copy of the conjecture proof. Their agreement with the proposed
statement is checked by `scripts/ReferenceBridge.lean`.

Non-terminal simplification uses explicit `simp only` lemma lists. The generating
function proof separates coefficient shifting and the recurrence coefficient from
its four coefficient cases. This reduces dependence on the global simp set; it does
not guarantee compatibility with every future Mathlib version. Recheck against the
platform's actual pin before submitting.

## Other problems

[A267622 — Rule 187 row encoding](problems/a267622/README.md): statement merged in #6406; proof #7242 is open with CI accepted; merge is pending. Follow-up is tracked in its [plan](problems/a267622/PLAN.md).

[A267623 — Rule 187 centre column](problems/a267623/README.md): standalone statement and proof, archived sources, and reproducible validation are complete locally. Both official checker rehearsals accepted, and simulation matches all 1,001 terms. Statement PR #7472 merged unchanged; the exact-target proof check passed and proof PR #7656 is submitted. Its [plan](problems/a267623/PLAN.md) records independent review and pre-submission rechecks.

[A267920](problems/a267920/README.md) and [A267921](problems/a267921/README.md) — the Rule 243 pair, developed locally together. They share the automaton and crop, differing only in decimal-digit encoding versus binary evaluation. Publication and submission are authorized for this pair.

A273676 is skipped following its [local prior-work audit](problems/a273676/README.md): existing Lean proofs were found in a November 20 artifact. No new proof or submission is prepared.

A267610 has a [locally checked positive proof](problems/a267610/README.md) of the explicitly corrected A267700 relation and unchanged generating function. The original typo-disproof is archived. The GF-only statement #33330 merged; our adapted proof [#39513](https://github.com/lefttosolve2/open-math-agents/pull/39513) is submitted and monitored. Our revised 5,553-character proof is 9.52% shorter than competing #38793.

[A267445](problems/a267445/README.md), [A267447](problems/a267447/README.md),
and [A267442](problems/a267442/README.md) are skipped after verifying prior
Lean work by Derek Blair. Only local audit materials were prepared.

[A334502](problems/a334502/README.md) and [A334503](problems/a334503/README.md)
have separate workspaces. A334502 has a complete reduction and four checked
step proofs; [reduction #38651](https://github.com/lefttosolve2/open-math-agents/pull/38651)
merged after the competing parent proof. Step proofs #42854, #42927, #42988 and
#43068 are submitted; H1/H2 are green, H3/H4 running. The corrected watcher monitors them. The A334503 port is dropped after competing green proof #38245.

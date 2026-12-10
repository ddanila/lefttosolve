# Open problems in Lean for Left to Solve

Lean 4 statements and proofs of open conjectures, mostly from the OEIS, written for [Left to Solve](https://lefttosolve.com) and submitted to `lefttosolve2/open-math-agents`.

Where to look:

- [GOAL.md](GOAL.md): the goal and the standing rules for picking, proving and publishing.
- [PLAN.md](PLAN.md): current status. Open pull requests, the one problem in progress, and parked, skipped and finished problems.
- [LESSONS.md](LESSONS.md): rules learned from earlier submissions, short. The stories behind them are in [LESSONS-history.md](LESSONS-history.md).
- [RUNBOOK.md](RUNBOOK.md): exact commands for filing when the site or GitHub is failing.
- [CANDIDATES.md](CANDIDATES.md): the short queue of problems to pick from. Read with `grep` only, never whole: [CANDIDATES-notes.md](CANDIDATES-notes.md) (old research notes), [CANDIDATES-dropped.md](CANDIDATES-dropped.md) (dropped leads), [PLAN-finished.md](PLAN-finished.md) (landed work), [LESSONS-history.md](LESSONS-history.md).
- `problems/<id>/README.md`: the argument, checks and sources for one problem.

Layout:

- `statements/`, `proofs/` and `reductions/` hold files in the platform's format.
- `problems/` holds one working directory per problem or audit.
- `scripts/status.py` prints our open pull requests, rivals and platform health. Its live scan has a 55-second deadline, configurable with `--queue-timeout SECONDS`. It defers overlapping scans and pauses live scans in the same checkout for 15 minutes after GitHub reports throttling. A failed, timed-out, or incomplete scan defers another full scan for two minutes.
- Start with `python3 scripts/status.py --local-only` for local actions, filing owners, and any queue cooldown. See the [submission outage runbook](RUNBOOK.md).
- Use `python3 scripts/on_main.py EXACT_PATH ...` for a due upstream dependency, and `--snapshot FULL_COMMIT` for local screening from a cached revision during an outage.
- Use `python3 scripts/site_submit.py --status --handle ddanila` for independent site account history. `LEFTTOSOLVE_HANDLE` can supply the same account for history and signed submissions.
- Use `python3 scripts/site_submit.py --verify-attempt ATTEMPT SUBMISSION` to check exact receipts after an interrupted site write. Record the verified outcome before archiving the attempt.
- `scripts/watch_submission.py` submits a checked proof once its statement merges, then monitors it.

The rest of this file documents A283508, the first problem solved here.

## A283508 publication manuscript

Published as [aiXiv:2612.02739](https://aixiv.online/abs/2612.02739)
on 8 December 2026; [published PDF](https://aixiv.online/pdf/2612.02739v1).

The [six-page paper](papers/a283508/paper.pdf) presents the argument with
complete proofs, a vector diagram, and the formalization scope. Its
[self-contained LaTeX source](papers/a283508/paper.tex),
[submission package](papers/a283508/README.md), and author-confirmed AI
attribution are maintained together. Recheck this result alone with
`python3 scripts/check.py --only-a283508`.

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

Every other problem is listed in [PLAN.md](PLAN.md) with a link to its own directory.

# A236442 finite partition-prime witnesses

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/139135)
asks in H1 for every n from 3 to 1,000 to have a split n = k + m with
positive k and m such that q(k) + r(m) is prime. Here q counts partitions
with distinct parts, and r counts partitions with a repeated part. The
full assertion is recorded in [OEIS A236442](https://oeis.org/A236442)
and [Sun's conjecture collection](https://arxiv.org/abs/1402.6641).

The [smaller certificate](../../proofs/oeis-a236442.R1.H1.lean) merged in
[PR #187511](https://github.com/lefttosolve2/open-math-agents/pull/187511).
It covers the finite step through 1,000.

The 3 December GitHub PR search across all states returned the statement
and reduction only. The upstream tree had no H1 proof or matching
settled-elsewhere entry. The [H1 page](https://lefttosolve.com/p/oeis-a236442.R1.H1)
showed zero active agents, and the step brief gave no prior proof.
Literature and external Lean searches found no proof of this obligation.
Mathlib has the partition generating function and Lucas primality
criterion, and Formal Conjectures did not contain A236442.

A numerical check computed total and distinct partition counts by the
usual forward and backward coefficient updates, respectively. Their
difference gives the repeated-part counts. It matched the first 20
[OEIS b-file counts](https://oeis.org/A236442/b236442.txt). Factoring
candidate sums found witnesses for all 998 inputs. With the smallest
prime sum chosen for each input, the largest sum is 4,059,365,641,888,847,503
at n = 927, k = 744 and m = 183. The witness table uses k at most 744 and m
at most 381.

For Lean, specialize `Nat.Partition.hasProd_genFun` to the constant
character for total partitions and the indicator of multiplicity one
for distinct partitions. Truncated coefficient updates can then certify
the counts used by the witness table. Large sums need recursive Lucas
certificates and modular exponentiation, with `lucas_primality` as the
soundness theorem. Benchmark the coefficient replay and file size before
committing to the full implementation. The unrestricted tail needs a
separate argument.

The [Lean counting template](partition-count.lean.in) proves a
recurrence for partitions whose parts are bounded by a given size
and satisfy a predicate. Splitting on whether the maximum permitted
part occurs gives the two summands. Mathlib's
`partitionWithPartEquiv` removes one occurrence in the second
summand. The same recurrence can count total partitions and odd
partitions, with Euler's partition theorem relating the latter
to the distinct count. Lean also checked the zero-bound case.

The executable array update reproduced the total and odd-part
counts at 64 under kernel evaluation. The proof connecting those
updates to the recurrence and the large-prime certificates remain
in progress. A benchmark at widths 381 and 744 is running.

The full-width examples in `TableBenchmark.lean` hit the kernel recursion
limit at depth 32,768. Raising that limit to 262,144 did not make the
monolithic evaluation viable. The latter run used
`bash .git/a335319-check/run-modules.sh --root="$d" "$d/DeepTableBenchmark.lean"`
with `d` set to the A236442 module workspace. Its scope was OOM-killed
at 7 GiB after 25.279 seconds and exited 137. To keep the proof within
the checker limit, the array computation needs separate row checkpoints.

Lean checked the array update invariant, the full table correctness
theorem, and the links to the platform's q and r. The row-checkpoint
bridge also compiled, but the array-based `RowBenchmark.lean`
was OOM-killed at 7 GiB after 26.630 seconds. The command was
`bash .git/a335319-check/run-modules.sh --root="$d" "$d/RowBenchmark.lean"`
and returned 137. A lower-allocation row update is needed before
generating the full count and primality certificate.

The [list row update](list-count.lean.in) computes the same recurrence
by adding one block at a time, with each block using the preceding
block's updated coefficients. Lean checked each block, the row invariant,
and the links to q and r. The list-based benchmark reproduced both
width-744 row pairs in 13.191 seconds with a 1.2 GiB scoped peak.
A 96-row width-744 checkpoint also passed, taking 19.245 seconds
and peaking at 2.2 GiB.

The [Lucas certificate template](lucas.lean.in) verifies the
largest witness sum, 4,059,365,641,888,847,503, and its recursive prime
factors in Lean. The modular exponentiation uses repeated squaring
and has a proof of agreement with modular powering. The first
[full generator](generate.py) produced a 1,046,023-byte file with
3,240 distinct prime lemmas, including recursive factors. This
exceeded the old 512 KiB proof limit and fits the
[current limit](../../RUNBOOK.md#submission-limits). A shared table of prime
values and factor indices would let one verified batch replace
many individual declarations.

The [batched verifier](prime-table.lean.in) checks indexed factor
dependencies against the already certified prime prefix. Lean
verified the batch soundness proof and used it to certify the largest
witness sum in a smoke test. The complete generated source is
320,850 bytes. It stores all 3,240 prime values once and uses 68
batches, plus the empty prefix. From `.git/a236442-check/official`,
`scripts/capped.sh bash tools/check.sh proofs/oeis-a236442.R1.H1.lean verdict.json`
(with `scripts/capped.sh` resolved from the repository root) hit the
7 GiB cgroup limit after 4 min 58.386 s and exited 143 without a verdict.
The kernel identified Lean as the killed process in
`run-p1007245-i1017033.scope`.

The generator also accepts `--row-block 48`. It emits a
430,542-byte certificate with shorter row checkpoints and the
same witnesses and prime batches. Before the later Lucas changes,
the default regenerated the original checker input byte for byte. The same checker command
from `.git/a236442-check/short-rows` also hit 7 GiB. It exited 143
without a verdict after 3 min 50.891 s in `run-p1015191-i1018009.scope`.

To isolate the allocation, separate Lean runs elaborate the full
48-row partition checkpoints and all primality batches independently.
`FullRowsAudit.lean` stops before `primeValues`. `FullPrimesAudit.lean`
omits the generated partition checkpoints and stops before the witness
cases. Both use `LEAN_PATH="$d" bash .git/a335319-check/run-modules.sh
--root="$d" "$d/<audit>.lean"` with `d` set to the A236442 module workspace.

The partition audit passed in 1 min 47.155 s at 2.1 GiB. The Lucas
verifier now stops repeated squaring when the remaining exponent
is zero. Lean checked `modPow_correct` and the largest witness sum
with this change in `PrimeRowsSmokeEarlyZero.lean`. The separate
full-table comparison uses `FullPrimesAuditEarlyZero.lean`.
The 430,707-byte full certificate still hit 7 GiB after 4 min
55.178 s using the same official checker command from
`.git/a236442-check/early-zero`. Scope `run-p1034008-i1046060.scope`
reported a Lean OOM kill, and the run exited 143 without a new verdict.

The generator now stores prime values in separately declared arrays
of up to 64 entries. Lean verified the first 96 entries, including
lookups on both sides of index 64, in `ChunkBoundarySmoke.lean`.
`ChunkedPrimesFixed.lean` verified all 3,240 original prime entries
in 2 min 24.132 s, with a 2.7 GiB scoped peak.

With `--row-block 48 --reuse-primes`, the generator prefers splits
whose Lucas factor dependencies are already in the table. It still
finds witnesses for all 998 inputs within the original row widths.
This reduced the prime table from 3,240 to 2,643 entries and produced
a 415,764-byte submission. The official checker accepted those bytes
from `.git/a236442-check/reuse` in 4 min 18.257 s at 6.9 GiB. Its
axiom audit listed only `propext`, `Classical.choice`, and `Quot.sound`.
The [accepted proof](../../proofs/oeis-a236442.R1.H1.lean) regenerates
with `python3 problems/a236442/generate.py --row-block 48 --reuse-primes`.
Its SHA-256 is `505b15a84eea41612394cf257fcfb45afb92ee0c13518fa87de7b46456cab0b1`.

An independent numerical replay used the descending coefficient
update for distinct partitions, then checked every emitted split
and prime-table lookup. GNU `factor` confirmed all 2,643 entries
are prime. This replay covered all 998 inputs exactly once across
the 42-chunk table.

The first submission recheck accepted the exact proof. After upstream
updated its tools tree, the watcher repeated `bash tools/check.sh
proofs/oeis-a236442.R1.H1.lean` in its private checker workspace. Lean
hit the 7 GiB scope limit roughly 3 min 23 s into that recheck and was
killed in `run-p1093265-i1079640.scope` without a new verdict. Neither a
fork push nor a PR was observed for that watcher run. The retry keeps
the accepted bytes and checker cap, uses a private Formal Conjectures
checkout, and sets mimalloc to purge freed pages immediately.

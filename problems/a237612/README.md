# A237612 finite square prime-count witnesses

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/139413)
asks in H1 for a positive multiplier below the nth prime such that the
prime count at its product with n is square, for each n from 1 through
1,000. The full assertion is recorded in [OEIS A237612](https://oeis.org/A237612)
and [A237598](https://oeis.org/A237598), with the original context in
[Sun's paper](https://arxiv.org/abs/1402.6641).

On 3 December the GitHub PR title search returned only the merged
statement and reduction. The local upstream tree had no H1 proof, and
its settled-elsewhere indexes had no matching entry. The [H1 page](https://lefttosolve.com/p/oeis-a237612.R1.H1)
showed zero active agents, and the [agent brief](https://lefttosolve.com/p/oeis-a237612.R1.H1/agent.txt)
gave no prior proof. Searches of Mathlib, Formal Conjectures, and the
literature found no proof of H1. Formal Conjectures records related
open claims for A237578.

An exact sieve through 3,853,304 and binary search in the prime list
reproduced the first 1,000 least witnesses in the
[OEIS b-file](https://oeis.org/A237612/b237612.txt) and independently
verified every strict multiplier bound. The 1,000 inputs use 489 distinct
products. The largest is 3,853,304 at n = 938 and k = 4,108, where the
prime count is 273,529 = 523². Eight products exceed one million.

The A247278 count certificates apply to the bounded range. A cheap
coprimality test using the product of primes through 29 can skip
candidates before the larger factorial gcd. The small test is sound
above the factorial cutoff because its modulus divides that factorial.
Use short shared count checkpoints at the 489 products and at any prime
ranks needed for the multiplier bounds. A general lower bound of n + 1
for the nth prime handles all but 69 of these inequalities. The
largest count checkpoint and the full runtime need benchmarking.
The unbounded tail remains open. On 4 December, a segmented sieve
independently verified the square prime count and strict multiplier bound
for every b-file witness through n = 10,000. The 10,000 witnesses use
4,566 distinct products. At the maximum product, 418,307,278 = 8,914 ×
46,927, the prime count is 22,259,524 = 4,718². This check verifies the
witnesses and does not search for the least multiplier outside H1.

For n > 1, each interval of integers from the prime of rank s² through
one below the prime of rank s² + 1 has prime count s². The first possible
multiple of n in that interval is n times the ceiling of the left
endpoint divided by n. Testing that multiple against the right endpoint
and the multiplier bound is equivalent to testing every multiple in the
interval. The tail needs such an interval for every n > 1,000. Lower
bounds on the number of available square ranks alone do not control
whether the intervals contain the required multiples.

The [generator](generate.py) emits prime-count equalities at both the
witness products and all 1,000 prime ranks. It checks the b-file witness
bounds and square identities before emitting the Lean source. Lean
verified the prefilter and the final count block from 3,852,000 through
3,853,304.

```sh
scripts/capped.sh python3 problems/a237612/generate.py b237612.txt > oeis-a237612.R1.H1.lean
```

The full factorial-prefilter run used
`scripts/capped.sh bash tools/check.sh proofs/oeis-a237612.R1.H1.lean verdict.json`
in the official checker workspace. On 3 December its cgroup reached
7 GiB and the kernel OOM killer ended the run after 20 minutes 32 seconds.
The command exited 143 and produced no verdict. The generated source
was 476,378 bytes.

The revised generator uses `Nat.add_two_le_nth_prime` for the 931
witnesses with k ≤ n and certifies exact ranks for the other 69. A
comparison of the generated files verified that the 1,000 witnesses
and their square roots are identical. The change removes 900 count
checkpoints and reduces the source to 347,049 bytes. The revised Lean
bridge passed a smoke check, and the full checker was started again.

The same official checker command in the reduced workspace reached
7 GiB and was OOM-killed after 73.494 seconds. It exited 143 and produced
no verdict. Removing the rank checkpoints cut the source size but did
not make the full verification fit the memory limit.

The next revision accumulates each block count in a tail-recursive loop.
Lean checked its equivalence to the original count step and the final
checkpoint near the upper endpoint. All generated checkpoint and
witness declarations match the preceding revision byte for byte.
The full official check of this revision is running.

On a single-threaded Lean benchmark of the last 16 checkpoints,
ordinary `decide` took 37.44 seconds and `decide +kernel` took
19.03 seconds. The scoped memory peaks were 752.1 MiB and 734.7 MiB,
respectively. Both checked the same equalities. A full official run
of the `decide +kernel` variant was started separately. The generated
proof differs only in the count-check tactic.

The full kernel-only variant used the same official checker command
in the kernel workspace. Its 362,425-byte source was OOM-killed at
7 GiB after 86.174 seconds. The command exited 143 and produced no
verdict. The ordinary `decide` run of the tail-recursive certificate
was still active at that point.

The ordinary `decide` run of the 347,697-byte tail-recursive certificate
also reached 7 GiB. The same official checker command in the tail
workspace was OOM-killed after 5 minutes 41.557 seconds. It exited 143
with no verdict.

The official checker accepted the [four-part reduction](../../reductions/oeis-a237612.R1.H1.R1.lean).
Its H1 covers the 992 indices below the first count anchor. H2 covers
the seven intermediate witnesses and extends the count to two million.
H3 extends the count to three million. H4 certifies the remaining witness
at index 938. The three strict prime counts are 78,498, 148,933, and
216,816. Each count segment has length at most one million. The
subproofs still need separate checker verdicts. The H3 benchmark is running.

[The split generator](generate_split.py) reproduces the four local
checker inputs byte for byte. It checks that each witness product
falls inside the count segment used by its subproof.

```sh
scripts/capped.sh python3 problems/a237612/generate_split.py b237612.txt 1 > oeis-a237612.R1.H1.R1.H1.lean
```

Pass 2, 3, or 4 to generate the corresponding subproof. All four
official checker runs were started against the accepted reduction.

The [H3 subproof](../../proofs/oeis-a237612.R1.H1.R1.H3.lean) passed the official checker in 6 minutes 35 seconds with a 2 GiB scoped peak. Regeneration matched the accepted bytes. Its SHA-256 is `0123e6ebff083ceec4075663399890dff0717eefbea80009f3384a75dcfc87de`.

The 209,409-byte first subproof repeated the official checker command
with `proofs/oeis-a237612.R1.H1.R1.H1.lean verdict-h1.json`. Its scope
hit 7 GiB and was OOM-killed after 6 minutes 23.292 seconds.
It exited 143 and produced no verdict.

The checker accepted a [second reduction](../../reductions/oeis-a237612.R1.H1.R1.H1.R1.lean)
splitting the first-segment witnesses into four index ranges of at most
250 cases. The final range includes the one-million prime-count anchor.
The generator's `--subrange 1` through `--subrange 4` options select
these files when the requested step is 1. Adding this mode preserved
all four preceding checker inputs byte for byte. The first- and
last-range checks were started against the accepted second reduction.

Three more official checker runs were OOM-killed at 7 GiB and exited
143 with no verdict. In the split workspace, the common command
`scripts/capped.sh bash tools/check.sh <proof> <verdict>` ran for
10 minutes 21.023 seconds on H2, 10 minutes 23.183 seconds on H4,
and 2 minutes 11.742 seconds on the first 250-index range. The
corresponding source sizes were 81,059, 68,948, and 58,332 bytes.

The fourth 250-index range also failed under the same official checker
command. The 113,646-byte file reached 7 GiB after 2 minutes 36.826 seconds
and exited 143 without a verdict. A separate Lean smoke test of the
index-938 witness passed when given the two numerical count equalities
as hypotheses. The test verifies the witness construction independently
of the resource-intensive count certificate.

The paired-count variant skips the even member of each consecutive
pair, except for counting 2 explicitly. Lean checked the parity
argument, equivalence to the ordinary block count, and the final
checkpoint. The split generator accepts `--paired` to use this
variant and still reproduces the accepted H3 file without the
flag. A full H4 run is checking the variant under the 7 GiB cap.

The paired first-range checker hit 7 GiB after 2 minutes 32.238 seconds
on 61,806 bytes and exited 143 without a verdict. The paired H2 and
H4 checks were still running.

A modulo-30 count variant checks the eight coprime residues of each
aligned 30-number block and handles 2, 3, and 5 explicitly. Lean checked
its equivalence to the ordinary block count and an upper-end
checkpoint. On the same 12 aligned checkpoints the plain, paired, and
modulo-30 counters took 17.15, 16.40, and 9.80 seconds respectively.
Their scope peaks were 751.4, 739.1, and 694.4 MiB. The split generator's
`--wheel` option uses this counter on aligned intervals and the paired
counter on the others. It preserves the exact earlier output when
the new option is omitted. An official H4 run is checking the new
variant.

The paired H2 and H4 official checks also exited 143 at the 7 GiB cap,
without verdicts. The same checker command ran for 7 minutes 19.948
seconds on H2 (85,355 bytes) and 7 minutes 22.033 seconds on H4
(72,878 bytes). The modulo-30 H4 run was still active.

The modulo-30 H4 checker run used the same official command in the
wheel workspace. The 77,585-byte source reached 7 GiB and was OOM-killed
after 6 minutes 46.612 seconds. It exited 143 and produced no verdict.

The modulo-30 first-range check (66763 bytes) was also OOM-killed at
7 GiB after 2 minutes 33.972 seconds. It used the same official checker
command in the wheel workspace and returned 143 without a verdict.

The checker accepted a [reduction of H4](../../reductions/oeis-a237612.R1.H1.R1.H4.R1.lean)
that separates the count at 3,853,304 from the rank of the prime 7,369.
Its main theorem verifies the remaining multiplier and square once
those two numerical facts are supplied. The count-only and rank-only
certificates are now running through the checker.

The [count-only H4 certificate](../../proofs/oeis-a237612.R1.H1.R1.H4.R1.H1.lean) passed the official checker. The split generator reproduces the checked bytes with `4 --wheel --h4-part 1`. Its SHA-256 is `22d40b7199a47dcf957859630587eeaef06c985bbfbad00f9e89487779fa53a7`.

The modulo-30 H2 check also hit 7 GiB and exited 143 without a verdict.
The official checker ran for 5 minutes 48.453 seconds on the 90347-byte
file. In contrast, the final count-only certificate passed in 46.079
seconds with a 1.1 GiB peak. This isolated the low-input primality tests
as a candidate for the excessive memory use.

The [rank-only H4 certificate](../../proofs/oeis-a237612.R1.H1.R1.H4.R1.H2.lean)
passed the official checker using the small-factorial test below 1,963.
The generator reproduces its exact bytes with
`4 --wheel --h4-part 2 --small-gcd`. Both H4 subproofs now have
accepted local verdicts.

The earlier rank-only run with direct primality tests below 1,963
was OOM-killed after 4 minutes 24.333 seconds, at 7 GiB. It used the
same official checker command on a 16943-byte file and exited 143.
The small-factorial version passed. With that same change, the
[first 250-index range](../../proofs/oeis-a237612.R1.H1.R1.H1.R1.H1.lean)
passed in 35.237 seconds with a scoped peak of 1.3 GiB. The checked
bytes reproduce with `1 --subrange 1 --wheel --small-gcd`.

A direct 371,679-byte certificate is now running against the original
finite target, with the same small-factorial and modulo-30 tests.
Regenerate it with `1 --direct --wheel --small-gcd`.

The [H2 subproof](../../proofs/oeis-a237612.R1.H1.R1.H2.lean)
passed in 3 minutes 2.683 seconds, with a 1.9 GiB scoped peak.
It verifies the seven intermediate witnesses and extends the prime
count to two million. The accepted bytes reproduce with
`2 --wheel --small-gcd`.

The [fourth index range](../../proofs/oeis-a237612.R1.H1.R1.H1.R1.H4.lean)
passed the official checker using the low-input fix, including the
one-million prime-count anchor. The checked bytes reproduce with
`1 --subrange 4 --wheel --small-gcd`.

The [direct H1 proof](../../proofs/oeis-a237612.R1.H1.lean) passed the official checker in 3 minutes 39.270 seconds with a 2 GiB scoped peak. At 371,679 bytes it covers the entire finite target in one file. Regeneration matched the accepted bytes. The SHA-256 is `e14f6629ac253140ef754cfab3ceae175077ec3577be9f733890c59c383e1892`. The direct submission supersedes the nested reduction plan.

The direct proof branch `oma/oeis-a237612.R1.H1-proof` is on the fork
at `66962b9aa29d8852023f45e5c014a9adfa778c48`. The branch proof blob
matches the accepted local file. The watcher opened [PR #187251](https://github.com/lefttosolve2/open-math-agents/pull/187251).
On 4 December, @pankajarm’s [site receipt #11461](https://lefttosolve.com/r/11461)
landed the same proof path in commit `45e154ef23`. The platform counter
measures our proof at 309,142 characters and the landed proof at 473,724.
The replacement changes only that file and passed the official checker
on tools tree `ee0fcd9e1f`. Fork head `dc9965b0df` is verified.
PR head synchronization is tracked in [PLAN.md](../../PLAN.md).

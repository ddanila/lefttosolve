# A334052 finite replay

The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/143442) splits the conjecture into positivity through index 155,724 and the window equality and offset bound needed for the periodic continuation. The audited upstream statement and reduction have Git blob IDs `b592646aa05113712d4a6f80c316f32caeab3e65` and `c63c6af6ca36f8f22641e5ed66b60a5760485980`.

The numerical screen stores the prefix sums ending before the current last term. It tries starting indices from newest to oldest and takes the first whose prefix sum plus the target appears among those endpoints. The target is positive at each step, so an endpoint summing to the target must lie strictly after its start. The scan reproduced all 85 terms of the [OEIS b-file](https://oeis.org/A334052/b334052.txt), found a positive offset at each of the 155,721 new indices and verified the consecutive windows and intervening offset bound. The maximum offset was 12,188 and the run made 93,079,505 prefix-sum lookups. Its two-column output has SHA-256 `91c03333f27775f8d3147e6c86af3e7a90149d013fa0aab716f179ef198e3656`.

Compile with `c++ -O2 -Wall -Wextra -Werror -std=c++20 problems/a334052/screen.cpp -o /tmp/a334052-screen` and run `/tmp/a334052-screen` to reproduce the output.

On 3 December the all-state PR search, upstream tree, six settled lists, and pinned external libraries showed no exact H1 proof. The live brief showed zero agents working on H1. The literature search found the OEIS source but no independent proof of this exact finite claim. The hypothesis is bounded. A 14-bit offset table would use about 364 KB in base64 before Lean code.

For each target value `t`, let `B` mark the prefix sums. Then `B &&& (B >>> t)` marks the sum coordinates starting a range of sum `t`. For the transition at zero-based index `i+1` with claimed offset `d`, require a hit at `P[i-d]` and no hit in `(P[i-d], P[i]-t]`. The only repeated positive prefix sum comes from the initial zero term. At that coordinate the later index determines the minimum offset, so the certificate also checks that the proposed start is the last index with its prefix sum. Marking all prefix sums is sound because the upper bound ensures the corresponding endpoint is no later than `i`.

There are 4,612 target values. Grouping by target and coordinate sections of 1,048,576 bits gives 114,822 active pairs and 15.1 GB of cumulative shift and intersection input per operation. The coordinate intervals themselves cover 9.1 GB of bits cumulatively. Each section needs a halo of at most 12,188 bits for the shifted endpoint mask. This gives a route using fixed-size bitset operations and reusable prefix masks, with independent kernel checks by section. Kernel runtime and memory remain to be measured.

A section-size sweep on the same offsets counted every transition-to-section reference, each distinct target and section pair, and the total size of their input masks including a target-sized halo. The estimates measure cumulative input volume for one mask operation per pair.

| Section width in bits | Distinct pairs | Transition references | Input volume |
| ---: | ---: | ---: | ---: |
| 16,384 | 4,514,376 | 4,594,836 | 9.745 GB |
| 65,536 | 1,179,135 | 1,265,568 | 9.791 GB |
| 262,144 | 337,325 | 433,198 | 11.092 GB |
| 1,048,576 | 114,822 | 225,140 | 15.065 GB |
| 4,194,304 | 44,961 | 173,065 | 23.580 GB |

The 262,144-bit sections save about 4 GB of cumulative input relative to 1,048,576-bit sections at the cost of roughly tripling the pair count. Both widths are candidates for the first kernel benchmark.

The working encoding now stores 64 offsets per hexadecimal natural number. Each block contains a 4-bit offset width, a 27-bit starting prefix sum, and the offsets at that block's width. This permits random access without constructing the full offset array in the kernel. A round trip recovered all 155,724 offsets. The 498,437-byte benchmark file checked the initial offsets, the final sum, and all 2,433 block boundaries in 37.92 seconds under the 7 GiB cap. Observed cgroup memory reached 7.18 GB (6.69 GiB) before the run finished. The full transition checks will need separate batches to leave room for their working data.

The compiled Lean witness check accepted all 155,721 transitions. In the same 106.49-second benchmark, the kernel checked the final 64 witnesses. The combined witness and clipped-section check passed six evaluator samples and a kernel check of transition 155,722 in a 13.89-second run. The current direct implementation rebuilds masks per transition, so these checks establish soundness and sample behavior while leaving reuse and total kernel runtime to be measured.

Packed section cuts remove the binary searches from mask construction. Lean checks the neighboring prefix sums against each supplied cut before using its mask. The 520,456-byte benchmark accepted 512 transitions in the evaluator and the final 32 in the kernel, with a combined wall time of 38.75 seconds. This run used a larger evaluator sample than the previous 37.91-second benchmark, so it does not isolate a speedup.

The proof now derives H1 from checks of every fixed-size transition batch plus the block-boundary checks. The kernel accepted a 128-transition late batch in 42.64 seconds in a 521,847-byte file. Packing adjacent offset blocks into pairs reduces the packed data from 491,437 to 481,703 bytes. An independent round trip recovered all 2,434 original block integers. A full-range Lean evaluator run over 77 batches of up to 2,048 transitions is in progress.

The paired encoding passed the full-range Lean evaluator run over all 155,721 transitions in 61.68 seconds, including elaboration and the kernel check of the initial offsets and final sum. A separate kernel probe of one 2,048-transition batch was killed at the 7 GiB cgroup limit at 22:38:31 UTC on 3 December. The command was `LEAN_NUM_THREADS=1 scripts/capped.sh timeout 420s … lean LargeBlockProbe.lean`, and the tested proposition was `checkBlock packedCut packedBlock 2048 75 = true`. The kernel log reported 7,031,424 KiB of anonymous RSS for the killed Lean process. The scope was memory-limited with swap disabled. Further kernel checks need smaller independent declarations or a structurally cheaper replay.

Four consecutive 128-transition declarations passed in a single paired-table kernel run in 105.78 seconds. This confirms smaller declarations can share a file under the cap, but that rate cannot cover the full range in 30 minutes. The draft four-obligation reduction produced by `generate_reduction.py` is 513,226 bytes and passed the kernel and the local platform lint against the exact parent. Its obligations are the prefix-block boundary check and three disjoint ranges of transition batches. The transition ranges still need smaller checked proofs or a faster kernel check before filing this reduction.

The first reduction obligation now has a standalone proof in `boundary-proof.lean.in`. It passed local platform lint and a kernel check against the compiled draft reduction in 25.86 seconds. The transition subdivisions are still open. Repeating the certificate source in a child module was insufficient for Lean to identify its private checker with the parent's checker, including after replacing private structures with product types.

The checker now carries the current packed offset block while forming a section mask, so it only reloads the table when the walk crosses into a new block. Lean proved the cached walk equivalent to the original mask construction. The same late 128-transition batch passed in 26.32 seconds end to end, compared with 42.64 seconds for the previous benchmark. A separate run measured 16.06 seconds for the basic transition checks and 4.41 seconds for the sorted mask queries on that batch. The basic checks are the next runtime bottleneck.

The basic checks now test the offset at the chosen start directly, and the cached hit query checks that its endpoint is within the available prefix. The packed offset table also selects one group at a time. In a capped kernel probe, the late 128-transition batch took 4.155 seconds after initialization and the final shorter batch took 3.166 seconds. The 516,214-byte reduction draft now checks the prefix boundaries itself and splits the transition batches into four ranges. The draft and first child passed local platform lint. A capped run of the reduction and its complete first child is in progress.

Generate each transition proof with `python3 problems/a334052/generate_quarter.py 1` through `4`, changing the argument to select the corresponding `H1` through `H4`. The current reduction covers batch ranges 0–304, 305–608, 609–912, and 913–1216, respectively. All four generated leaves passed local platform lint. The earlier `boundary-proof.lean.in` is retained as evidence for the superseded draft, whose first hypothesis was the prefix-boundary check.

All four range kernel checks are running concurrently at one Lean thread and 7 GiB per scope on the 61 GiB proving machine. The exact reduction and leaf files also passed lint in an isolated checker directory. Its checker, lint, staging, audit and catalogue inputs were matched by Git blob to upstream `f1a34071ad`. The full checker runs remain pending until kernel replay gives a verdict on each range.

The exact H4 leaf passed standalone kernel replay in 1,146.30 seconds (19 minutes 6 seconds). Its SHA-256 is `d116f2290608db42c010190e795e450d0a4cf2acf87b2759a6821e7d840c0341`. Its source matches the file staged for the official checker. H1–H3 and the full checker verdicts are still pending.

The official checker accepted the 516,214-byte reduction in 63.08 seconds. Its SHA-256 is `71d9859dcc37b0560f202f08cab8e24786d2f4fe7870d660061f132f73abd780`, and the axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`. The exact H4 leaf is now running through the official checker. H1–H3 standalone replays remain active.

H1 and H3 passed standalone kernel replay. The H1 run took 1,658.30 seconds including compilation of the imported reduction. H3 took 1,519.17 seconds with the reduction already compiled. Both source files match the staged official inputs byte for byte, and both official checks are running alongside H4. H2 standalone replay remains active.

H2 passed standalone kernel replay in 1,585.82 seconds. Its SHA-256 is `ace6db0db45b6901f068c8d755e4d2c766ae1108510d9351c7c340bf49714c4c`, and its exact bytes are now running through the official checker. All four standalone range replays passed within the checker limits. The four official checks are running in separate pinned checkouts.

The official checker accepted H4 in 1,209.77 seconds and reported only the axiom `propext`. Official H1–H3 checks remain active.

Upstream merged Daniel Zagaynov's complete proof of the original statement in commit `64d313a363d5f8f856ad31d7852e14e62b5dee4f`. The merged proof has blob `ea301b2f67ecd4490fba325e7ff6ffb2f33665a3` and 483,918 characters by the platform counter. Our 500,061-counted-character reduction covers only H1, so it supplies no shorter replacement for the complete proof. The remaining three official leaf runs were stopped. [Merged proof](https://github.com/lefttosolve2/open-math-agents/blob/64d313a363d5f8f856ad31d7852e14e62b5dee4f/proofs/oeis-a334052.lean)

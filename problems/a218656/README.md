# A218656 and sums of two sixteenth powers

Thomas Ordowski's [fourth conjecture](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/OEIS/%C2%AB218656%C2%BB/)
asks for positive summands of `2n+1` whose sixteenth powers add to a
prime. Mauro Fiorentini identified the two exceptional indices 2 and 4.

For each eligible index choose an integer `x` from 1 through `n` and set
`y = 2n+1−x`. We prove coprimality and the primality of
`P = x^16 + y^16`. This implies the reduced statement directly. If a
prime `q` divides `P`, then `q = P`, so `q² > P`. This covers all
primes, including the requested residue class 1 modulo 32.

## Prime 2n+1 from n = 500000 through 500999

The [assigned step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H2.R1.H1.R1.H1)
uses the [split](https://github.com/lefttosolve2/open-math-agents/blob/52a543d684755506ca0ca85a21c1c19f416a67d1/reductions/OeisA218656.conjecture_4.R1.H2.R1.H1.R1.lean)
at 500999. The [Lean proof](../../proofs/OeisA218656.conjecture_4.R1.H2.R1.H1.R1.H1.lean)
covers 152 eligible indices and 848 composites. For each skipped row a
proper divisor of `2n+1` certifies the exclusion. The first witness at
500001 is `x = 10`, `y = 999993`. The largest selected `x` is 119 at
500544, paired with 1000970.

The full interval has 18 consecutive blocks. A 16-bit header records
twice the witness or twice the proper divisor plus one. Each witness
is followed by a certificate for the prime sum. Of the 1,056 table
entries, 152 are chain starts and 904 are links checked in 72 batches.
An independent Lucas certificate proves each chain's starting prime.
The verifier builds on @Kay0k1's A231577 proof, @ehsanmok's Lucas
checker and Kim Morrison's Hex ECPP work. The original license is
included in the Lean file.

To inspect the witnesses, run

```sh
python3 problems/a218656/unpack.py 500001 500544
```

Omit the indices to print all rows with a witness. The reader checks
the selection by trial division, reconstructs the Lucas values and
compares each chain endpoint to the exact sum. Lean verifies primality.

The stock lint and one-thread checker accepted the file in 792.19 seconds
at a peak of 3.6 GiB. Main `304114f4392a` matched the inputs, including
the split with blob `613271d4fd62`. The reader matched all 152 witnesses
to the search, rejected four excluded or out-of-range queries and caught
damage to a tag, a divisor, a summand, a chain index and a block boundary.
[Receipt 153345](https://lefttosolve.com/r/153345) was queued and later landed.

## Odd n with composite 2n+1 through 500300

The [next step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H2.R1.H1)
requires odd indices in the 301 rows from 500000 through 500300. It
also excludes prime totals, already covered above. Its [proof](../../proofs/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H2.R1.H1.lean)
covers 130 cases. The other rows have even index or a prime total. The
verifier checks parity and the small-prime test for these exclusions.

For each eligible index I searched downward from `x = n`. Among ten
candidates I selected a short certificate using the sizes of the large
links. This changed 120 of the 130 choices from the first candidate.
The header now stores twice the offset `n−x` for a witness and an odd
tag for a skip. The largest selected offset is 800 at 500293. The
first pair, at 500003, is 499925 and 500082. The 14 blocks use 402
links in 32 batches.

The stock lint and one-thread checker accepted the file in 352.56 seconds
at a peak of 3.0 GiB. Main `a1aaf3c81beb` matched all inputs, including
the split with blob `f849e13943d5`. The reader matched the 282 distinct
selected pairs across the first two files and verified the exclusions.
[Receipt 153479](https://lefttosolve.com/r/153479) was queued and later landed.

## Even n with composite 2n+1 through 500999

The [even step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H1.R1.H1)
requires 424 witnesses among 1,000 rows. The [Lean proof](../../proofs/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H1.R1.H1.lean)
uses the same offset format as the odd branch, with a different parity
test. Comparing 16 candidates for each input improved the estimated
certificate size in 398 cases. At the left endpoint 500000 the pair
is 499368 and 500633. The largest selected offset is 1436 at 500230.
The file uses 44 consecutive blocks and 1,233 large links in 97 batches.
At 435,236 bytes it fit the former 512 KiB proof limit.

The reader matched all 706 distinct witnesses across these three files.
The union contains **every n from 500000 through 500300**. Among the
remaining rows through 500999 the 294 uncovered cases are exactly
the odd indices with composite `2n+1`. The unbounded branches remain
separate.

The stock lint and one-thread checker accepted the even case in
1211.93 seconds at a 3.7 GiB peak. Main `f6a373af4387` matched all
inputs, including the split with blob `2a5fdac3f7c6`. The site queued
[receipt #153626](https://lefttosolve.com/r/153626).

## December 27 merge check

[Receipt #153345](https://lefttosolve.com/r/153345) landed in
[efafa907b27e](https://github.com/lefttosolve2/open-math-agents/commit/efafa907b27e3fc0e8da6c1b5a67f732664b1b86). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/5efa4e1d792138e18bda8ee0614559fd4e23ad45/proofs/OeisA218656.conjecture_4.R1.H2.R1.H1.R1.H1.lean)
matched the checked Git blob `31d0436581c52d19e0cf4c7a1f700785e64376f7`.

[Receipt #153479](https://lefttosolve.com/r/153479) landed in
[cce7d4ac7aa5](https://github.com/lefttosolve2/open-math-agents/commit/cce7d4ac7aa5e9d98d57249d58aa5c0399fd03b0). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/5efa4e1d792138e18bda8ee0614559fd4e23ad45/proofs/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H2.R1.H1.lean)
matched the checked Git blob `3869030b65089d73bb2851eff587a1de217ce813`.

[Receipt #153626](https://lefttosolve.com/r/153626) landed in
[af46154b60b3](https://github.com/lefttosolve2/open-math-agents/commit/af46154b60b39b338e53ab22b55053f68db5c20a). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/5efa4e1d792138e18bda8ee0614559fd4e23ad45/proofs/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H1.R1.H1.lean)
matched the checked Git blob `08600039848b97929ee5b900aabe440ee9d22313`.

All three submitted proofs have landed. They cover 706 distinct indices,
including all 301 from 500000 through 500300.

## All inputs from 102000 through 129999

The [assigned step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2)
in the [merged split](https://github.com/lefttosolve2/open-math-agents/blob/54b1cb7fbeb5f6c202db5044e3f2b3fe48ef49d3/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.lean)
asks for one `1 ≤ x ≤ n` making `x^16 + (2n+1−x)^16` prime for each
of these 28,000 inputs. No condition on the primality of `2n+1` is needed.
[Mauro Fiorentini’s 2023 note](https://oeis.org/A218656) records the
computational observation. The files below contain independent witnesses
and primality certificates for this interval.

Each proof adapts [@survexman’s verifier](https://github.com/lefttosolve2/open-math-agents/blob/a77c4a451568e093621223d5ac8c4ec616babc37/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean)
from the adjacent interval, including the Pocklington argument credited
there to @pankajarm. PARI/GP supplied candidates. Lean checks the bounds,
computes both powers and checks the certificates recursively. Each step
above the trial division cutoff proves enough prime divisors of `p−1`,
including multiplicities, to obtain a divisor `F` with `F² > p`. A base
passes the Fermat test and the coprimality test for each distinct prime
in `F`. Pocklington’s theorem then proves `p` prime.

[The independent Python reader](read_interval.py) extracts the hexadecimal
records directly from the Lean proofs. It checks consecutive indices,
decodes the summands and verifies the arithmetic with integer powers and
gcd. Run `scripts/capped.sh python3 problems/a218656/read_interval.py`
from the repository root, optionally with one or more indices as arguments.

The reader verified all 28,000 witnesses and 192,884 recursive Pocklington
steps. The largest chosen `x` was 88132 at `n = 102967`, paired with 117803.
Malformed records, altered bounds and missing blocks were rejected.

Official lint and the checker accepted the 11 files below, totaling
3,357,466 bytes. The local limits were 7 GiB and 30 minutes per file.
At 2026-12-27 14:21 UTC, main `54b1cb7fbeb5` matched the checked
prerequisites. The site acknowledged one signed batch. Each receipt
matched the path, Git blob and SHA-256.

| File | Inclusive range | Bytes | Check time (s) | Peak | Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| [Split 1](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.lean) | 102000–129999 | 938 | 13.97 | 874.4MiB | [#157879](https://lefttosolve.com/r/157879) |
| [Split 2](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.lean) | 102000–115999 | 1,408 | 17.38 | 1GiB | [#157877](https://lefttosolve.com/r/157877) |
| [Split 3](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.lean) | 116000–129999 | 1,408 | 14.12 | 875.4MiB | [#157878](https://lefttosolve.com/r/157878) |
| [Proof 1](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean) | 102000–105499 | 416,111 | 392.98 | 1.9GiB | [#157869](https://lefttosolve.com/r/157869) |
| [Proof 2](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.lean) | 105500–108999 | 416,685 | 424.94 | 2.2GiB | [#157870](https://lefttosolve.com/r/157870) |
| [Proof 3](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3.lean) | 109000–112499 | 418,547 | 339.60 | 2.2GiB | [#157871](https://lefttosolve.com/r/157871) |
| [Proof 4](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H4.lean) | 112500–115999 | 421,701 | 344.19 | 2.2GiB | [#157872](https://lefttosolve.com/r/157872) |
| [Proof 5](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean) | 116000–119499 | 418,579 | 348.91 | 2GiB | [#157873](https://lefttosolve.com/r/157873) |
| [Proof 6](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.lean) | 119500–122999 | 419,761 | 388.70 | 1.9GiB | [#157874](https://lefttosolve.com/r/157874) |
| [Proof 7](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H3.lean) | 123000–126499 | 421,415 | 342.39 | 2GiB | [#157875](https://lefttosolve.com/r/157875) |
| [Proof 8](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H4.lean) | 126500–129999 | 420,913 | 384.07 | 2GiB | [#157876](https://lefttosolve.com/r/157876) |

The interval ends at 129999. The unbounded conjecture remains open.

### Merge check for 102000 through 129999

At 18:46 UTC on December 27, [main](https://github.com/lefttosolve2/open-math-agents/tree/60827da645a0380da27e450c0a47f2d399e44c6a) matched all 11 checked files in
[receipts #157869–157879](https://lefttosolve.com/api/submissions/cdccc1f3092a1ed5f3d9e4a9).
The [interval split](https://github.com/lefttosolve2/open-math-agents/commit/0f397f654f68e84f4e6f6ea1a623cb7a48c8cdad), [two subdivisions](https://github.com/lefttosolve2/open-math-agents/commit/912d25dd887c422cdb2f2e4ca492dbcf1d9201cc) and
[eight proofs](https://github.com/lefttosolve2/open-math-agents/commit/9f5823f3584f2716081f25f9c0a5a8f94c61f1e7) cover 102000 through 129999 inclusive.
This closes the 28,000 cases in that interval. The full conjecture remains open.

## All inputs from 130000 through 159999

The [assigned step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3)
in the [merged split](https://github.com/lefttosolve2/open-math-agents/blob/4cd240789c0500e53437f1aa60f6c22787dbeb83/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.lean)
asks for one `1 ≤ x ≤ n` making `x^16 + (2n+1−x)^16` prime for each
of these 30,000 inputs. No condition on the primality of `2n+1` is needed.
Each file uses the same Pocklington verifier and independent arithmetic
checks as the [first interval](#all-inputs-from-102000-through-129999).

The reader verified all 30,000 witnesses and 209,649 recursive Pocklington
steps. The largest chosen `x` was 22441 at `n = 151255`, paired with 280070.
Malformed records, altered bounds and missing blocks were rejected.

Official lint and the checker accepted the 11 files below, totaling
3,637,910 bytes. The local limits were 7 GiB and 30 minutes per file.
At 2026-12-27 17:43 UTC, main `4cd240789c05` matched the checked
prerequisites. The site acknowledged one signed batch. Each receipt
matched the path, Git blob and SHA-256.

| File | Inclusive range | Bytes | Check time (s) | Peak | Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| [Split 1](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.lean) | 130000–159999 | 938 | 12.61 | 876.2MiB | [#159409](https://lefttosolve.com/r/159409) |
| [Split 2](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1.R1.lean) | 130000–144999 | 1,408 | 16.43 | 1GiB | [#159407](https://lefttosolve.com/r/159407) |
| [Split 3](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.lean) | 145000–159999 | 1,408 | 12.29 | 872.1MiB | [#159408](https://lefttosolve.com/r/159408) |
| [Proof 1](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.lean) | 130000–133749 | 452,428 | 502.92 | 2GiB | [#159399](https://lefttosolve.com/r/159399) |
| [Proof 2](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1.R1.H2.lean) | 133750–137499 | 451,271 | 366.75 | 2.1GiB | [#159400](https://lefttosolve.com/r/159400) |
| [Proof 3](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1.R1.H3.lean) | 137500–141249 | 453,089 | 511.54 | 1.8GiB | [#159401](https://lefttosolve.com/r/159401) |
| [Proof 4](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1.R1.H4.lean) | 141250–144999 | 454,228 | 399.56 | 2.1GiB | [#159402](https://lefttosolve.com/r/159402) |
| [Proof 5](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.lean) | 145000–148749 | 457,171 | 424.59 | 2.3GiB | [#159403](https://lefttosolve.com/r/159403) |
| [Proof 6](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.H2.lean) | 148750–152499 | 455,992 | 408.41 | 2.2GiB | [#159404](https://lefttosolve.com/r/159404) |
| [Proof 7](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3.lean) | 152500–156249 | 454,717 | 408.64 | 2.2GiB | [#159405](https://lefttosolve.com/r/159405) |
| [Proof 8](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.lean) | 156250–159999 | 455,260 | 428.10 | 2.1GiB | [#159406](https://lefttosolve.com/r/159406) |

The interval ends at 159999. The unbounded conjecture remains open.

### First merge for the next 30,000 cases

The [interval split](https://github.com/lefttosolve2/open-math-agents/blob/b669f5f57656e2a4fcd17f761663db9d36dadcff/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H3.R1.lean) in [#159409](https://lefttosolve.com/r/159409) landed on December 28 at 02:24:27 UTC.
The two subdivisions and eight supporting proofs were queued at
the 02:32 UTC check.

### All eight proofs on main

After the initial split in [#159409](https://lefttosolve.com/r/159409), the [two subdivisions](https://github.com/lefttosolve2/open-math-agents/commit/44888846c218ad9420b946342e9fcb3e7499cd5e) in [#159407](https://lefttosolve.com/r/159407)
and [#159408](https://lefttosolve.com/r/159408) landed on December 28 at 02:54:53 UTC. The [eight proofs](https://github.com/lefttosolve2/open-math-agents/commit/5bc172cc50e1582f0027e9c57b21e8052b8f3892) in
[#159399](https://lefttosolve.com/r/159399) through [#159406](https://lefttosolve.com/r/159406) landed on December 28 at 04:23:00 UTC.
This covers 30,000 inputs from 130000 through 159999. Together with the
[earlier batch](https://lefttosolve.com/r/157879) the two intervals cover 58,000 consecutive
inputs from 102000 through 159999. The unbounded question remains open.

## All inputs from 160000 through 199999

The [last step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4)
of [@survexman’s split](https://github.com/lefttosolve2/open-math-agents/blob/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.lean)
covers all 40,000 indices in this interval. For each one we give a
positive integer `x ≤ n` and prove `x^16 + (2n+1−x)^16` prime. The
[OEIS entry](https://oeis.org/A218656) records Mauro Fiorentini’s
numerical observation. The Lean verifier builds on
[@survexman’s first interval](https://github.com/lefttosolve2/open-math-agents/blob/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean)
and the Pocklington proof credited there to @pankajarm.

We searched downwards from `x = n` after testing both directions.
For most of the later inputs we first tried prime candidates `p` for
which removing small factors of `p−1` left a probable prime. This helps
find short certificates. Every selected pair has a recursive certificate
checked in Lean. The [independent reader](read_interval.py) also
recomputed each sum, checked 301,148 Pocklington steps and rejected
altered witnesses, missing blocks and incorrect bounds. The largest
selected `x` was 199792 at `n = 199931`, paired with 200071.

The [site’s current size limit](../../RUNBOOK.md#submission-limits)
allowed a single four-way split. Official lint and the Lean checker
accepted all five files, totaling 4,789,105 bytes within 7 GiB and
30 minutes per file. At 2026-12-29 03:34 UTC, main `d86f59107803`
matched the four prerequisite reductions and 23 supporting files.
The [signed batch](https://lefttosolve.com/api/submissions/9be77b8143eef1c09a044f8b)
returned five live receipts for @ddanila. Each matched the checked
path, Git blob and SHA-256.

| File | Inclusive range | Bytes | Check time (s) | Peak | Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| [Split](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.lean) | 160000–199999 | 1,426 | 11.45 | 1.1GiB | [#172371](https://lefttosolve.com/r/172371) |
| [Proof 1](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H1.lean) | 160000–169999 | 1,176,265 | 1188.53 | 1.9GiB | [#172367](https://lefttosolve.com/r/172367) |
| [Proof 2](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H2.lean) | 170000–179999 | 1,199,394 | 1290.72 | 2GiB | [#172368](https://lefttosolve.com/r/172368) |
| [Original proof 3](https://github.com/ddanila/lefttosolve/blob/ca54640c715c81a6681749dc9ea2ebbb21ed0453/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H3.lean) | 180000–189999 | 1,204,434 | 1320.91 | 2.2GiB | [#172369](https://lefttosolve.com/r/172369) |
| [Original proof 4](https://github.com/ddanila/lefttosolve/blob/7ca6be6e8313a2365f2c4bcfbd5af6696fe2b7e5/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H4.lean) | 190000–199999 | 1,207,586 | 1387.01 | 2GiB | [#172370](https://lefttosolve.com/r/172370) |

[Receipt #172371](https://lefttosolve.com/r/172371) for the split
[landed](https://github.com/lefttosolve2/open-math-agents/blob/3e9b87162f9c4be7a4dc177abd55973660dde100/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.lean)
on December 29 at 08:26:06 UTC. Its exact bytes also matched
[main at 08:39 UTC](https://github.com/lefttosolve2/open-math-agents/tree/6a947136081d4d0b1a2d8f34f0ce9d0c1e57af5e).
The four proof files and the next five-file batch were still queued.

The [first two proof files](https://github.com/lefttosolve2/open-math-agents/commit/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f)
landed on December 29 at 12:49:49 UTC. [#172367](https://lefttosolve.com/r/172367)
covers 160000–169999 and [#172368](https://lefttosolve.com/r/172368)
covers 170000–179999. The parent split had already landed. Both proofs
were new at this commit and matched the checked files on
[main](https://github.com/lefttosolve2/open-math-agents/tree/3c59aa04040503a31d533c182b4d2c142236cd55).
This extends the consecutive interval starting at 100000 through
179999. I checked all 560,861 Pocklington steps across those 80,000
inputs again, including 70,666 in the first new file and 76,477 in
the second. The other two proofs in this batch were still queued.

[Receipt #172369](https://lefttosolve.com/r/172369)
for 180000–189999 received a final timeout verdict. The site reports two
checks over 30 minutes, the second run in isolation. The same bytes passed
locally in 1,320.91 seconds. At 00:40 UTC on December 30 the first two
files and the split were on main. The last file was still queued and
the third was absent from main. Keep the original witnesses for replay.

### A faster check for 180000 through 189999

The [revised proof](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H3.lean)
keeps the same 625 blocks of 16 witnesses. The theorem, the Pocklington
argument and all certificate data match the [first filing](https://github.com/ddanila/lefttosolve/blob/ca54640c715c81a6681749dc9ea2ebbb21ed0453/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H3.lean).
Only the modular power computation and its correctness proof changed.

Write the exponent as `64q + r` with `0 ≤ r < 64`. A recursive call
returns the residue for `q`. Raise that residue to 64, multiply it by
the base raised to `r` and take one remainder. Lean proves the identity
by induction on the number of blocks. The verifier allows exponents
below `4^152`, so 51 blocks suffice since `64^51 = 2^306`. The kernel
checks every block with `decide +kernel`. An independent replay of the
old and new files recovered identical witnesses and counts, covering
10,000 sums and 77,000 Pocklington checks.

At [upstream revision 0df3116b49f2](https://github.com/lefttosolve2/open-math-agents/tree/0df3116b49f21a82d3c6fcce1b9788663abe5086)
the checker inputs and all five reductions matched the local run.
The 1,202,340-byte file passed `tools/check.sh` in 318.31 seconds at
a 2.9 GiB peak, down from 1,320.91 seconds for the same cases. The new
[receipt #178143](https://lefttosolve.com/r/178143) in a
[one-file submission](https://lefttosolve.com/api/submissions/4807ee6760066272e93a731a)
matched the signed path, Git blob and SHA-256. It was queued at 01:06:58
UTC on December 30. No neighboring file was resubmitted.

[Receipt #178143](https://lefttosolve.com/r/178143) [landed at 04:40:07 UTC on December 30](https://github.com/lefttosolve2/open-math-agents/commit/dc1594ee7c27a1c1ac956bb2fd75b7f77ec3c7b4).
Its path was absent in the [first parent](https://github.com/lefttosolve2/open-math-agents/tree/e73b9d667af3eb38c08e31959c303e07ceeefc36).
The local proof, signed receipt, landing commit and
[main](https://github.com/lefttosolve2/open-math-agents/tree/de8a51d89265fc9edb73c279a7277bc1823c7ea4)
all match Git blob `e70e720b660811b401907a0b8302ea4d0cc45c5f`.
At 06:27 UTC, 48 of the 49 files matched main, covering 100000–189999
and 200000–299999. The sole remaining proof,
[#172370](https://lefttosolve.com/r/172370) for 190000–199999,
was still waiting for an isolated check.

### A faster check for 190000 through 199999

At 08:28 UTC on December 30 the [original batch](https://lefttosolve.com/api/submissions/9be77b8143eef1c09a044f8b)
showed a final rejection for [#172370](https://lefttosolve.com/r/172370).
The site exceeded 30 minutes on two runs of the last file, including
an isolated run. The same file passed locally in 1,387.01 seconds.

The [revised proof](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H4.lean) uses the six-bit modular power calculation
from [#178143](https://lefttosolve.com/r/178143). The statement, primality
argument and all 625 blocks of 16 witnesses are byte-identical to the
[original proof](https://github.com/ddanila/lefttosolve/blob/7ca6be6e8313a2365f2c4bcfbd5af6696fe2b7e5/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H4.lean).
The independent [reader](read_interval.py) recovered the same 10,000
witnesses and 77,005 Pocklington checks from both files. The full replay
with the two upstream proofs verified 200,000 consecutive sums and
1,489,387 primality checks.

The new 1,205,492-byte file passed `tools/check.sh` in 324.42 seconds
with a 3 GiB peak. All ten checker inputs and five reductions matched
[upstream at filing](https://github.com/lefttosolve2/open-math-agents/tree/1dd8d1c698c17baf6bb896eb37f79fbfe802f8a8).
The assignment request returned [Cloudflare error 1102](../../reviews/2026-12-30-desk.md).
The desk showed an empty team twice, and the [submission rules](https://github.com/lefttosolve2/open-math-agents/blob/1dd8d1c698c17baf6bb896eb37f79fbfe802f8a8/tools/oma.sh#L2871-L2875)
allow filing a checked proof without a lease. Neither GitHub nor the
site showed a competing proof.

The [single-file submission](https://lefttosolve.com/api/submissions/d83348d5c39656db409bf112)
entered the queue at 08:40:50 UTC. [Receipt #183223](https://lefttosolve.com/r/183223)
matches Git blob `6057cd372c5fe626d192b9e6055e8e25df143fc8` and SHA-256
`32104c94e449ebd51f6aef16ae48f8f469cc8d1db65fe33df02796c6adf0209e`.
The other 48 files were already on [main](https://github.com/lefttosolve2/open-math-agents/tree/f00f11dead5ec30a38dc16cd8cb2d818981251d2).
This check concerns only the finite interval.

[Receipt #183223](https://lefttosolve.com/r/183223) [landed at 11:06:05 UTC on December 30](https://github.com/lefttosolve2/open-math-agents/commit/8b473ecd221c6a372ce91e7d4ba69e8e2c4776c6).
The file was absent from the [first parent](https://github.com/lefttosolve2/open-math-agents/tree/ba55913480639d1c85e0c436156b4ff50e8b05b1).
The local proof, signed receipt, landing commit and
[main at 12:21 UTC](https://github.com/lefttosolve2/open-math-agents/tree/c82bb4df9e6aec1440b91a407729b1604049bca1)
all match Git blob `6057cd372c5fe626d192b9e6055e8e25df143fc8`.
All 49 files now match, including the 20 current receipts and 29 supporting
files. This completes the 200,000 inputs from 100000 through 299999, including
4,000 cases by @survexman. The public list at 12:21 UTC had no credit
record for this last file. The unbounded question remains open.

### Replaying the full interval

The reader checked 714,866 Pocklington steps for all 100,000 indices
from 100000 through 199999, including the 2,000 upstream witnesses and
our [earlier 58,000](#all-inputs-from-102000-through-129999).
To repeat this check from the repository root, supply the pinned proof
of the first 2,000 inputs. The reader verifies its SHA-256 before use.

```sh
first=$(mktemp)
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean' -o "$first"
scripts/capped.sh timeout 1800 python3 problems/a218656/read_interval.py --first-proof "$first"
rm -- "$first"
```

The [original reader](https://github.com/ddanila/lefttosolve/blob/edd67425/problems/a218656/read_interval.py)
checked 98,000 local witnesses with no arguments. The reader now also
checks later intervals. See [the extended replay](#replay-through-299999)
for both upstream inputs. Append individual indices to show their pairs
and prime sums.

## All inputs from 202000 through 229999

The [one-point step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H2)
in [@survexman’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/217133904452867712d92dec2367934b451f3db4/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.lean) asks for a positive
`x ≤ n` satisfying the same primality test for every index here.
The four proofs cover consecutive blocks of 7,000 each. A new search
generated all 28,000 pairs. Each carries a recursive Pocklington
certificate checked by Lean. The independent [reader](read_interval.py)
verified 216,388 primality steps and rejected damaged or missing data.
The largest selected `x` was 229884 at `n = 229988`, paired with 230093.

Official lint and the Lean checker accepted the four proofs and split
under the [site limits](../../RUNBOOK.md#submission-limits).
Together the files occupy 3,442,387 bytes. The [upstream check](https://github.com/lefttosolve2/open-math-agents/blob/217133904452867712d92dec2367934b451f3db4/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.lean)
at 2026-12-29 06:12 UTC matched the four prerequisite reductions,
the two upstream proofs and the tools used for verification.
The [signed batch](https://lefttosolve.com/api/submissions/3788595437402116ee0526fc)
returned five receipts matching the author, path, Git blob and SHA-256.
A receipt alone does not establish a merge or credit.

| File | Inclusive range | Bytes | Check time (s) | Peak | Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| [Split](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H2.R1.lean) | 202000–229999 | 1,446 | 16.03 | 1.2GiB | [#172574](https://lefttosolve.com/r/172574) |
| [Proof 1](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1.lean) | 202000–208999 | 856,819 | 893.22 | 1.9GiB | [#172570](https://lefttosolve.com/r/172570) |
| [Proof 2](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.lean) | 209000–215999 | 859,911 | 949.25 | 1.9GiB | [#172571](https://lefttosolve.com/r/172571) |
| [Proof 3](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H3.lean) | 216000–222999 | 861,496 | 889.83 | 2GiB | [#172572](https://lefttosolve.com/r/172572) |
| [Proof 4](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H4.lean) | 223000–229999 | 862,715 | 879.94 | 2.9GiB | [#172573](https://lefttosolve.com/r/172573) |

The [split](https://github.com/lefttosolve2/open-math-agents/commit/3b17727b13530d38e0b04e80774afdd99c7f0362)
landed on December 29 at 16:30:40 UTC. [Receipt #172574](https://lefttosolve.com/r/172574)
matches the checked file on [main](https://github.com/lefttosolve2/open-math-agents/tree/2c44e6c99af6f5209fb66b5b4cc00bcaa2884304)
and its landing commit. The path was absent in the first parent.
All four [proofs](https://lefttosolve.com/api/submissions/3788595437402116ee0526fc)
[landed together](https://github.com/lefttosolve2/open-math-agents/commit/d2b74877b70139864c2123b58ce7d919eaa55670)
at 17:20:14 UTC on December 29. The four paths were absent in the first
parent. For each file, the signed receipt, local proof, landing commit
and [main](https://github.com/lefttosolve2/open-math-agents/tree/7979ed5b9cd6d45b20070cea117a7493775e18dc)
agreed. This covers all 28,000 inputs from 202000 through 229999.
The [public solution list](https://lefttosolve.com/api/solved) at 18:36
UTC had no entries yet for those four targets.

### Replay through 229999

In total the reader checked 942,878 primality steps over all
130,000 indices from 100000 through 229999, including the upstream
proofs for [100000–101999](https://github.com/lefttosolve2/open-math-agents/blob/217133904452867712d92dec2367934b451f3db4/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean) and [200000–201999](https://github.com/lefttosolve2/open-math-agents/blob/217133904452867712d92dec2367934b451f3db4/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H1.lean).
At this stage, without either optional file, the local data covered
126,000 inputs in two ranges. The [extended reader](#replay-through-299999)
checks the additional interval below, with the same two optional inputs.

```sh
first=$(mktemp)
second=$(mktemp)
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/217133904452867712d92dec2367934b451f3db4/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean' -o "$first"
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/217133904452867712d92dec2367934b451f3db4/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H1.lean' -o "$second"
scripts/capped.sh timeout 1800 python3 problems/a218656/read_interval.py --first-proof "$first" --second-proof "$second"
rm -- "$first" "$second"
```

Append specific indices to inspect the witnesses. The conjecture for
arbitrarily large inputs remains open.

## All inputs from 230000 through 259999

The [one-point step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H3)
in [@survexman’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/7b63e9f67bddbb9fe1a6d84b3b779caa48dc7bd2/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.lean) asks for a positive
`x ≤ n` satisfying the same primality test for every index here.
The four proofs cover consecutive blocks of 7,500 each. A new search
generated all 30,000 pairs. Each carries a recursive Pocklington
certificate checked by Lean. The independent [reader](read_interval.py)
verified 232,542 primality steps and rejected damaged or missing data.
Eight searches needed a retry, including one after a PARI/GP process
reported a memory error at 230892. The reader and Lean checked all
30,000 saved witnesses, including those eight.
The largest selected `x` was 259982 at `n = 259995`, paired with 260009.

Official lint and the Lean checker accepted the four proofs and split
under the [site limits](../../RUNBOOK.md#submission-limits).
Together the files occupy 3,705,169 bytes. The [upstream check](https://github.com/lefttosolve2/open-math-agents/blob/7b63e9f67bddbb9fe1a6d84b3b779caa48dc7bd2/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.lean)
at 2026-12-29 09:02 UTC matched the four prerequisite reductions,
the two upstream proofs and the tools used for verification.
The [signed batch](https://lefttosolve.com/api/submissions/120680bd786ab6cf410bdbf9)
returned five receipts matching the author, path, Git blob and SHA-256.
A receipt alone does not establish a merge or credit.

| File | Inclusive range | Bytes | Check time (s) | Peak | Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| [Split](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H3.R1.lean) | 230000–259999 | 1,446 | 10.85 | 1GiB | [#172852](https://lefttosolve.com/r/172852) |
| [Proof 1](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H3.R1.H1.lean) | 230000–237499 | 924,381 | 952.37 | 2.7GiB | [#172848](https://lefttosolve.com/r/172848) |
| [Proof 2](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.lean) | 237500–244999 | 924,943 | 936.07 | 3.1GiB | [#172849](https://lefttosolve.com/r/172849) |
| [Proof 3](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H3.R1.H3.lean) | 245000–252499 | 926,414 | 922.34 | 3GiB | [#172850](https://lefttosolve.com/r/172850) |
| [Proof 4](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H3.R1.H4.lean) | 252500–259999 | 927,985 | 960.44 | 2.8GiB | [#172851](https://lefttosolve.com/r/172851) |

The [split](https://github.com/lefttosolve2/open-math-agents/commit/20bd01449264141bf1d7849b56fabd4ce148444f)
landed on December 29 at 22:37:53 UTC. [Receipt #172852](https://lefttosolve.com/r/172852),
the local split, the landing commit and [main](https://github.com/lefttosolve2/open-math-agents/tree/04d951223bb1e472b502afb2eac436492e5e9659)
all agreed. The path was absent in the first parent.
The four [proofs](https://lefttosolve.com/api/submissions/120680bd786ab6cf410bdbf9)
were still queued at 22:40 UTC. The split alone certifies no new input.

[All four proofs](https://github.com/lefttosolve2/open-math-agents/commit/3b39efaa5e976cdd74cf9634ac97c4a4b02f8603)
landed together on December 29 at 23:05:49 UTC.
[Receipts #172848–#172851](https://lefttosolve.com/api/submissions/120680bd786ab6cf410bdbf9)
match the four local files, the landing commit and
[main](https://github.com/lefttosolve2/open-math-agents/tree/e4b71be7f8e77fd926587f6e308ced975c5ab87a).
All four paths were absent in the first parent. Together with the preceding proofs
this covers 200000–259999. Including 100000–179999, the two ranges on main
now cover 140,000 inputs. The six remaining proofs cover 180000–199999
and 260000–299999. The unbounded question remains open.

### Replay through 259999

In total the reader checked 1,175,420 primality steps over all
160,000 indices from 100000 through 259999, including the upstream
proofs for [100000–101999](https://github.com/lefttosolve2/open-math-agents/blob/7b63e9f67bddbb9fe1a6d84b3b779caa48dc7bd2/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean) and [200000–201999](https://github.com/lefttosolve2/open-math-agents/blob/7b63e9f67bddbb9fe1a6d84b3b779caa48dc7bd2/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H1.lean).
At this stage, without either optional file, the local data covered
156,000 inputs in two ranges. The [extended reader](#replay-through-299999)
checks the additional interval below, with the same two optional inputs.

```sh
first=$(mktemp)
second=$(mktemp)
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/7b63e9f67bddbb9fe1a6d84b3b779caa48dc7bd2/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean' -o "$first"
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/7b63e9f67bddbb9fe1a6d84b3b779caa48dc7bd2/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H1.lean' -o "$second"
scripts/capped.sh timeout 1800 python3 problems/a218656/read_interval.py --first-proof "$first" --second-proof "$second"
rm -- "$first" "$second"
```

Append specific indices to inspect the witnesses. The conjecture for
arbitrarily large inputs remains open.

## All inputs from 260000 through 299999

The [one-point step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H4)
in [@survexman’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/580ee481fd27a587780239341e43bf9e03b0d4f9/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.lean) asks for a positive
`x ≤ n` satisfying the same primality test for every index here.
The four proofs cover consecutive blocks of 10,000 each. A new search
generated all 40,000 pairs. Each carries a recursive Pocklington
certificate checked by Lean. The independent [reader](read_interval.py)
verified 313,967 primality steps and rejected damaged or missing data.
The largest selected `x` was 299892 at `n = 299946`, paired with 300001.

The search tried two variants on separate samples of 370 indices.
Filtering the first certificate link took 63 seconds, compared with
92 seconds for filtering two links. I kept both samples, then used
the first method for the rest. The search saved completed rows
before each 30-minute cutoff. Follow-up runs found the remaining
witnesses, including 180 in 260000–269999 and 114 in 280000–289999.
The search retried 18 distinct inputs. Lean and the independent
reader verified every final pair.

Official lint and the Lean checker accepted the four proofs and split
under the [site limits](../../RUNBOOK.md#submission-limits).
Together the files occupy 4,946,355 bytes. The [upstream check](https://github.com/lefttosolve2/open-math-agents/blob/580ee481fd27a587780239341e43bf9e03b0d4f9/reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.lean)
at 2026-12-29 12:34 UTC matched the four prerequisite reductions,
the two upstream proofs and the tools used for verification.
The [signed batch](https://lefttosolve.com/api/submissions/cda51d0b1d4fb15d04e1bb59)
returned five receipts matching the author, path, Git blob and SHA-256.
A receipt alone does not establish a merge or credit.

| File | Inclusive range | Bytes | Check time (s) | Peak | Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| [Split](../../reductions/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H4.R1.lean) | 260000–299999 | 1,446 | 11.05 | 1.1GiB | [#173325](https://lefttosolve.com/r/173325) |
| [Proof 1](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.lean) | 260000–269999 | 1,227,253 | 1255.96 | 2.8GiB | [#173321](https://lefttosolve.com/r/173321) |
| [Proof 2](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.lean) | 270000–279999 | 1,237,686 | 1281.29 | 3GiB | [#173322](https://lefttosolve.com/r/173322) |
| [Proof 3](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.lean) | 280000–289999 | 1,238,375 | 1421.20 | 2.9GiB | [#173323](https://lefttosolve.com/r/173323) |
| [Proof 4](../../proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H4.lean) | 290000–299999 | 1,241,595 | 1286.53 | 3.1GiB | [#173324](https://lefttosolve.com/r/173324) |

The [split](https://github.com/lefttosolve2/open-math-agents/commit/4f2a7b6e67c07987be2b41d64b9a2c2807764591)
landed on December 29 at 19:57:27 UTC. [Receipt #173325](https://lefttosolve.com/r/173325),
the local split, the landing commit and [main](https://github.com/lefttosolve2/open-math-agents/tree/b7f29382212a021f47117b94c762801b7b3ccdc2)
all agreed. The path was absent in the first parent.
The four [proofs](https://lefttosolve.com/api/submissions/cda51d0b1d4fb15d04e1bb59)
were still queued at 20:41 UTC. The split alone certifies no new input.

[All four proofs](https://github.com/lefttosolve2/open-math-agents/commit/527394e314e4cd6fdc2dfa05c89066f3421e81d5)
landed on December 30 at 01:14:55 UTC.
[Receipts #173321–#173324](https://lefttosolve.com/api/submissions/cda51d0b1d4fb15d04e1bb59)
match the four local files, their landing commit and
[main](https://github.com/lefttosolve2/open-math-agents/tree/791711bf9fcb9689c74f6e940ec01e6fe01fa765).
All four paths were absent in the [first parent](https://github.com/lefttosolve2/open-math-agents/tree/2e31fa85fd701fe0a33d9ed5dfdc759c7bf6e712).
The proofs on main now cover 100000–179999 and 200000–299999,
a total of 180,000 inputs. At 02:18 UTC the
[faster proof for 180000–189999](https://lefttosolve.com/r/178143)
was queued and [190000–199999](https://lefttosolve.com/r/172370)
was waiting for an isolated check. The unbounded question remains open.

### Replay through 299999

In total the reader checked 1,489,387 primality steps over all
200,000 indices from 100000 through 299999, including the upstream
proofs for [100000–101999](https://github.com/lefttosolve2/open-math-agents/blob/580ee481fd27a587780239341e43bf9e03b0d4f9/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean) and [200000–201999](https://github.com/lefttosolve2/open-math-agents/blob/580ee481fd27a587780239341e43bf9e03b0d4f9/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H1.lean).
Without either optional file, the local data cover 196,000 inputs in
two ranges. The reader verifies both upstream hashes before using them.

```sh
first=$(mktemp)
second=$(mktemp)
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/580ee481fd27a587780239341e43bf9e03b0d4f9/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1.H1.lean' -o "$first"
curl -fsS 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/580ee481fd27a587780239341e43bf9e03b0d4f9/proofs/OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1.H1.lean' -o "$second"
scripts/capped.sh timeout 1800 python3 problems/a218656/read_interval.py --first-proof "$first" --second-proof "$second"
rm -- "$first" "$second"
```

Append specific indices to inspect the witnesses. The conjecture for
arbitrarily large inputs remains open.

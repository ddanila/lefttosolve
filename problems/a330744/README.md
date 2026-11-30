# A330744 skips a divisor count

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/100910) says that the divisor-record signatures from A330744 form a subsequence of the signatures from A330745. The formal definitions use signature lists before primorial deflation. Tail sums recover the original signature from its deflation, so a missing signature also gives a missing deflated value.

An exact enumeration of canonical prime products through 1,927,522,396,800 gives 4,857 candidates and 20 selected left records. The last selected record has signature (7,4,2,1,1,1,1,1,1), divisor count 7,680, and deflation 8,280, matching term 20 of the published A330744 table.

An independent computation of the right sequence enumerates multiplicative partitions of the next prescribed divisor count and minimizes the corresponding consecutive-prime products, with twice the current value as an upper bound. Its first 48 signatures agree with the published A330745 terms. The 47th and 48th terms have divisor counts 6,912 and 8,064 respectively. These are indices 46 and 47 in Lean.

Every right step strictly increases the divisor count. Doubling a canonical value increments the first exponent and increases the count, and the minimizing fold preserves that new count. Consequently the right sequence skips 7,680 permanently. The Lean gap argument checks this deduction conditional on the three numerical facts. The first combined kernel evaluation reached its two-minute execution timeout. The separate left-record kernel check passed under a 6 GiB cap. The right recurrence also passed a separate kernel check under the same cap once split into individual steps. The complete disproof passed the official check in 100 seconds, with a peak process RSS of approximately 5.3 GiB. It depends only on propext, Classical.choice, and Quot.sound. The original checked proof SHA-256 was `bd42694a1f3be753b717594b326157d2079de19d27b682becfc551e3a9e2ddad`. The [standalone Python verifier](verify_gap.py) reproduces the finite computations using exact integers and no downloaded data.

Sources: [A330744](https://oeis.org/A330744) and [A330745](https://oeis.org/A330745).

Removing redundant per-stage heartbeat overrides reduced the checker-accepted proof to 7,229 counted characters. The revised file passed the official checker in 99 seconds. Its SHA-256 is `ffe9bb050d8e07f8b1a16bcf9e780771e0216b5217c1bd157929f76741e2c71a`.

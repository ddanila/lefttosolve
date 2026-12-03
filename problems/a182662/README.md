# A182662 finite prime-pair witnesses

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/138279)
asks in H1 for positive witness counts through 3,000, except at
divisors of 12. A witness is a prime `p < n` for which both
`3(p + p_q) − 1` and `3(p + p_q) + 1` are prime, where
`q = n − p` and `p_q` is the `q`-th prime. The unrestricted
statement implies the twin prime conjecture. [OEIS entry](https://oeis.org/A182662)

The PR search found the merged statement and reduction and no proof PR.
The platform reported no active H1 agent. Searches of the
settled-elsewhere indexes, Mathlib, Formal Conjectures, related sequences,
and literature did not yield an existing proof of the finite obligation.

An exact sieve found witnesses for all 2,994 required inputs. The
witnesses use 1,952 distinct prime ranks, with largest rank 2,990
and largest corresponding prime 27,329. The largest outer prime
was 82,009. The [OEIS b-file](https://oeis.org/A182662/b182662.txt)
also records a positive count at every required input.

A finite Lean proof can reuse the [A247278 prime-rank method](../a247278/README.md)
with a much smaller counting interval. Check each resulting witness
for membership in the defining set, then use its nonemptiness and
finiteness to prove the count positive. No uniform argument is
available for H2.

The completed Lean proof verifies the ranks with shared prime counts.
Each witness gives an element of the finite set defining the count, so
the count is positive. The official checker accepted the 461,960-byte
certificate on 2026-12-03 in 76 seconds, including the prerequisite build.

Regenerate the accepted certificate with
`python3 problems/a182662/generate.py` from the repository root.

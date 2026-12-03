# A167790 finite prime-prefix witnesses

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/137940)
asks in H1 for every one of the first 500 primes to divide a strictly
larger prime-prefix sum. The [OEIS entry](https://oeis.org/A167790)
conjectures that witnesses exist for every prime.

The 3 December screen found the merged statement and reduction and no
proof PR or live H1 agent. Searches of the platform indexes, Mathlib,
Formal Conjectures, related sequences and literature found no existing
proof of the finite obligation.

An exact sieve and cumulative sum located the first qualifying prefix
for every required prime. It matched all 61 overlapping terms of the
[OEIS b-file](https://oeis.org/A167790/b167790.txt). The 500 inputs use
473 distinct prefix lengths. The largest length is 13,443 for input
index 461, ending at prime 145,267 with sum 926,220,836.

The [generator](generate.py) emits bounded prime-count and prime-sum
checkpoints and the divisibility witnesses. The strict prime count
identifies a prime's rank through `Nat.nth_count`. An induction on the
endpoint relates the sum over primes below that endpoint to the
corresponding prime-prefix sum. The unbounded assertion remains open.

```sh
scripts/capped.sh python3 problems/a167790/generate.py > oeis-a167790.R1.H1.lean
```

The official checker accepted the [421,213-byte proof](../../proofs/oeis-a167790.R1.H1.lean). Regeneration matched the checked file byte for byte. Its SHA-256 is `57819996cf05528f9173c97f3b82902839108b6f4662d2cd7499f75e9f315964`.

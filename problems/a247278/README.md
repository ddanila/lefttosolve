# A247278 finite prime-rank obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140466)
asks for a positive index `k` and a square root `r` with
`k * n = p_k + r²` for each `2 ≤ n ≤ 3000`. The [OEIS b-file](https://oeis.org/A247278/b247278.txt)
supplies the witness indices. Sun's paper presents the unrestricted
claim as a conjecture. [OEIS entry](https://oeis.org/A247278) · [Paper](https://arxiv.org/abs/1409.5685)

The 3 December screen found the merged statement and reduction, no proof PR
in the searched states, and no active agent on H1. The platform's
settled-elsewhere indexes, Mathlib, Formal Conjectures, and searches for
external Lean proofs of this sequence and related sequences yielded no
formalization of the obligation.

An independent Eratosthenes sieve located the prime at every published witness
index. All 2,999 identities held by exact integer square roots. The 1,153
distinct indices reach 103,360, at `n = 2774`, with corresponding prime
1,347,191. The largest square root was 16,893.

The [A248044 checker run](../a248044/README.md) gives a route for H1.
Accumulate strict prime counts at the requested primes, using a factorial gcd
test for primality on the finite interval. Apply `Nat.nth_count` at each
prime to identify its index. Check each square identity on numerals after
passing the rank equality to a shared lemma. Including every requested prime
as an endpoint and adding boundaries at multiples of 2,000 yields 1,826
counting blocks. Benchmark that block size and keep the generated declarations
compact enough for the platform's 512 KiB limit. The unrestricted H2 has no
known cutoff.

The generated proof uses `1160!` for the gcd test above 1160 and certifies
strict prime counts in blocks of at most 2,000. The least-factor bound covers
the whole interval because `1161² > 1,347,191`. A separate lemma turns each
verified prime count and square identity into a witness. The sample block
starting at 1,344,000 passed Lean. The full generated file is 433,636 bytes.

Regenerate the proof with
`python3 problems/a247278/generate.py b247278.txt` from the repository root.

The official checker accepted the complete certificate on 2026-12-03 in
443 seconds, including the prerequisite build. It verified the prime ranks
and all 2,999 witness identities using only the allowed axioms. The
submission watcher is responsible for pushing the fork branch and filing H1.

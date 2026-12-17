# A266951 · Prime witnesses through 10,000

The [Lean proof](../../proofs/oeis-a266951.R1.H1.lean) establishes H1 of
[the reduction](https://github.com/lefttosolve2/open-math-agents/pull/188802).
For every integer n from 2 through 10,000 it provides a prime p such
that p − 2 and 6n − p are also prime. The witness set is nonempty,
so its least element is itself prime and hence positive. The
[OEIS conjecture](https://oeis.org/A266951) remains open above 10,000.

## Certificate

The original batch landed the reduction but its H1 file exceeded
the checker's memory limit. This version splits the interval into 64
blocks. Each declaration of the form `run a len code` encodes one
witness per input. Starting at n = a, read p as the remainder modulo
65,536, divide the code by 65,536 and advance n. Repeat len times.
The proof checks all three primes and combines adjacent intervals.

For inputs below 246 the checker decides primality directly. From
246 through 60,000 it tests coprimality with 245!. Every composite
in this range has a prime factor at most 245, and no prime in this
range divides the factorial. The file proves this test correct.

## Verification and filing

On December 17, 2026 the official checker accepted the file in 93.40
seconds against upstream main at `9c680e62e0ef`. Independent trial
division of the decoded triples also passed for all 9,999 consecutive
inputs. The checked Git blob is `e02033af3d95f4caa608c4c858c458a8ef6a70c2`.

[Receipt #103318](https://lefttosolve.com/r/103318) and
[PR #305706](https://github.com/lefttosolve2/open-math-agents/pull/305706)
refer to that same file. See [the filing inventory](../../filings.json)
for follow-up status. Check the existing PR before any further filing.

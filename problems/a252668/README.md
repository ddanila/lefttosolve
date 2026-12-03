# A252668 finite digit-sum witnesses

[Reduction #140718](https://github.com/lefttosolve2/open-math-agents/pull/140718)
asks in H1 for every prime index from 3 through 900 to have a power
of five whose decimal digit sum has odd part divisible by that prime.
The [source conjecture](https://oeis.org/A252668) is unbounded, and
this obligation only covers its specified finite range.

The 3 December all-state PR search found the statement and reduction
only. The upstream tree had no H1 proof, and the agent brief reported
zero active agents. The upstream settled-elsewhere files, Mathlib,
Formal Conjectures, sibling searches and the literature search yielded
no proof of this finite obligation. The neighboring [A252666](https://oeis.org/A252666)
uses powers of two and had an active agent on H1.

A base-10,000 integer search produced [898 witness rows](witnesses.txt)
with columns prime index, prime, and exponent. The largest exponent
is 29,808, for prime 5,507. The largest prime used is 6,997. An independent
Python check used trial division for prime indexing and exact decimal
expansion for every witness, including direct verification of the odd-part
divisibility. The same search found witnesses for all 798 indices in
the A252666 finite obligation, with largest exponent 29,887.

For Lean, certify the prime prefix through 6,997 with the existing
counting or sieve approach. Decimal digit sums can be computed in blocks
using division by a power of ten and the fact that padding with zeros
does not change the sum. Benchmark the largest exponent before assembling
the 898 verifications. Odd primes are coprime to powers of two, so no
kernel replay of the odd-part calculation is needed beyond the generic
proof of divisibility transfer.

Lean checked the [digit-sum and prime-step lemmas](digits.lean.in).
The digit-sum algorithm recursively splits at powers of ten and uses
16-digit leaves for inputs below its assumed decimal bound. Its
correctness theorem holds for every input and split depth. Lean also
proved that an odd prime dividing the digit sum divides its odd part,
and that a checked prime-free gap determines the next prime index.

The largest-witness smoke test verified that the decimal digit sum
of `5 ^ 29808` is 93,619, which is `17 * 5507`. The capped Lean run
finished in 5.839 seconds with a 1004.8 MiB peak, including imports and
the arithmetic lemmas.

The [generator](generate.py) emits a 262,889-byte certificate. It
certifies one prime rank and digit-sum check per witness and exhausts
the target indices in blocks of 30. Lean verified the first 27 prime
ranks and witnesses against the exact merged reduction. The first
full official check is running in `.git/a252668-check/official`.

The first full run used `scripts/capped.sh bash tools/check.sh
proofs/oeis-a252668.R1.H1.lean verdict.json` from the official workspace,
with the cap script resolved from the repository root. Lean reached
7 GiB after 58.473 seconds in `run-p1159025-i1091549.scope`. The command
exited 143 without a verdict. Those exact inputs regenerate from
commit `4230acfb`.

The revised evaluator forces each power, quotient, and remainder to
an integer value before passing it to the next split. Lean rechecked
the evaluator's correctness and the largest witness. The revised
263,190-byte certificate is running in `.git/a252668-check/strict`.

The 263,190-byte run from `strict` used the same official checker
command and hit 7 GiB after 60.592 seconds in
`run-p1162723-i1162241.scope`. It exited 143 without a verdict. Two
isolated Lean runs used `run-modules.sh` on `RankAudit.lean` and
`DigitAudit.lean` in `.git/a252668-check`. Both hit 7 GiB and exited
137, after 57.994 and 58.010 seconds respectively. The former checked
only prime ranks and the latter only digit-sum divisibility.

The revised prime-rank verifier uses gcd with `83!` for primes above
83, justified for inputs below `84^2` by the least-prime-factor bound.
The [range reduction](../../reductions/oeis-a252668.R1.H1.R1.lean) splits
indices 3–900 into four disjoint pieces. The generator's `--part`
option emits each certificate with the faster prime test and only the
digit checks needed for its range. The proposed reduction and all four
certificates are running under separate official checks.

The official checker accepted the reduction and all four range proofs.
Each regenerated file matched the accepted bytes. The parent reduction
watcher is running, and the proof watchers wait for it to merge.
These four checks cover all 898 required indices without a gap.

| Indices | Time | Peak | SHA-256 |
| --- | --- | --- | --- |
| [3–407](../../proofs/oeis-a252668.R1.H1.R1.H1.lean) | 1 min 16.779 s | 5.9 GiB | `f63732bfccdd73b26400c58aff27e6f1cc513f244bd15b1eaa1a512f32020ab8` |
| [408–602](../../proofs/oeis-a252668.R1.H1.R1.H2.lean) | 1 min 38.506 s | 6.4 GiB | `5e2f8855d1c47736150d51de0205a864c804e8832da48c40612f8b4af927b12a` |
| [603–760](../../proofs/oeis-a252668.R1.H1.R1.H3.lean) | 1 min 43.394 s | 6.2 GiB | `5aa7128e1f81f536373ef8b066cfa5e3e0bbcce284312fc89a87ce5aabfd5514` |
| [761–900](../../proofs/oeis-a252668.R1.H1.R1.H4.lean) | 1 min 46.658 s | 6.1 GiB | `1e2955845cbcc94f7d5622fd68e7a3493da1a8b86bf1eb7819500235489b22c7` |

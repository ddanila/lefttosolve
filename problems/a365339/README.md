# A365339 on the interval 31,957 through 32,957

The [checked proof](../../proofs/oeis-a365339.R2.H1.R1.H1.lean) gives
$g(n) = \pi(n)+64$ at every integer in this interval. Here $g$ is the
maximum length of a subsequence of $1,\ldots,n$ with nondecreasing Euler
totient. The [even step](https://lefttosolve.com/p/oeis-a365339.R2.H1.R1.H1)
uses this result directly. [A365339](https://oeis.org/A365339) asks for
every $n \ge 31957$, so the interval leaves the tail open.

## Witness and upper bound

[@GusEllerm’s proof of the odd step](https://github.com/lefttosolve2/open-math-agents/blob/8af0723de6b7/proofs/oeis-a365339.R2.H2.R1.H1.lean)
supplies the witnesses, primality and totient computations, and the argument
bounding a monotone set by its occupied chains. Both bounds ignore parity.

* The first 3,492 terms of the witness end at or below 31,957. There are
  3,428 primes up to that cutoff. Appending every prime from the cutoff
  through $n$, excluding the cutoff itself, preserves monotonicity.
* The 3,596 chains cover the integers from 1 through 32,957. In each chain,
  indices increase and totients strictly decrease, so a monotone subsequence
  uses at most one element. The last 104 chains start no earlier than the
  corresponding 104 additional primes. Only $\pi(n)-3428$ of those chains
  can contribute at $n$.

## Checking within the memory cap

The new proof packs the first 3,492 chains into twelve blocks of 291 and
checks the 104 remaining chains together. The append lemma checks each
boundary and shows the initial blocks consume no additional primes.
Coverage uses a bit for each index, with bit zero set as a sentinel. Their
bitwise union equals $2^{32958}-1$. The membership lemma turns any positive
set bit into a chain containing that index.

On December 26 the following command hit 7 GiB with the original single
order check at four threads and again at one. Changing just the coverage
test also hit 7 GiB at one thread. The blocked proof passed at one thread
in 113.14 seconds with a 3.7 GiB peak. A four-thread recheck passed in
105.16 seconds with a 3.2 GiB peak. Run from a staged upstream checkout
with the matching Formal Conjectures dependency and the project directory
in `PROJECT`.

```sh
LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0 OMA_LINT_MERGED=1 \
  "$PROJECT/scripts/capped.sh" timeout 1800 tools/check.sh \
  proofs/oeis-a365339.R2.H1.R1.H1.lean ../oeis-a365339.R2.H1.R1.H1.verdict
```

[Receipt 148757](https://lefttosolve.com/r/148757) matched the submitted
Git blob and SHA-256 at intake.

Receipt #148757 landed in [`906386364f23`](https://github.com/lefttosolve2/open-math-agents/commit/906386364f23d861fd8f8c45a28e5be68275bdee).
The December 26 main audit confirmed the exact checked bytes.

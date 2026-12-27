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
[Receipt 153345](https://lefttosolve.com/r/153345) is queued.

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
[Receipt 153479](https://lefttosolve.com/r/153479) is queued.

## Even n with composite 2n+1 through 500999

The [even step](https://lefttosolve.com/p/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H1.R1.H1)
requires 424 witnesses among 1,000 rows. The [Lean proof](../../proofs/OeisA218656.conjecture_4.R1.H2.R1.H2.R1.H1.R1.H1.lean)
uses the same offset format as the odd branch, with a different parity
test. Comparing 16 candidates for each input improved the estimated
certificate size in 398 cases. At the left endpoint 500000 the pair
is 499368 and 500633. The largest selected offset is 1436 at 500230.
The file uses 44 consecutive blocks and 1,233 large links in 97 batches.
At 435,236 bytes it fits the 512 KiB limit.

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

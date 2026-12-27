# A053000

[The question](https://oeis.org/A053000) concerns the least prime after
each square. The [first step](https://lefttosolve.com/p/OeisA53000.conjecture.R1.H2.R2.H2.R1.H1)
requires primes at distance at most 1854 after n² for 100001 ≤ n ≤ 100300.
Sample offsets at 100001, 100150 and 100300 are 16, 79 and 13.

The [parent](https://github.com/lefttosolve2/open-math-agents/blob/2c47f2a439439c5d48de3570650306f0fc4202dd/reductions/OeisA53000.conjecture.R1.H2.R2.lean)
by @mikkolaaks0 encodes offsets as digits and checks coprimality in bulk.
Here a balanced product of consecutive integers can supply every possible
small factor without a separate large integer certificate.

[The checked file](../../proofs/OeisA53000.conjecture.R1.H2.R2.H2.R1.H1.lean)
packs the offsets in base 137, subtracting one from each before encoding.
The largest offset in the list occurs at 100170 and gives the prime
10034029037. Every witness is below 100301². A single gcd with the
balanced product of 1 through 131072 therefore rules out all composite
witnesses. The kernel checks the gcd as well as the decoding argument.
The December 26 official check took 42.33 seconds at a 1.9 GiB peak.
The site issued [receipt #150920](https://lefttosolve.com/r/150920).

[Receipt #150920](https://lefttosolve.com/r/150920) landed in
[`0d1b835ab4a3`](https://github.com/lefttosolve2/open-math-agents/commit/0d1b835ab4a346191ada785bf5170249caa2829c).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c)
confirmed an exact match to the checked file.

## Prior verification of the Legendre interval

[The other finite step](https://lefttosolve.com/p/OeisA53000.conjecture.R1.H2.R2.H3.R1.H1)
requires a prime strictly between n² and (n+1)² for every integer from
11,489,125,293 through 11,489,125,593, inclusive.
[Sorenson and Webster, ANTS XVI, page 1](https://antsmath.org/ANTSXVI/papers/SorensonWebster.pdf)
report a computation verifying Legendre and the stronger Oppermann
assertion through n = 70,500,000,000,000. Both endpoints and all
intervening integers lie within their verified range. The heuristic
assumptions discussed in the paper concern the running time. This
covers the finite statement, leaving the infinite tail open.

On December 27 the site marked all 301 cases solved.
[@Falcury's Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/proofs/OeisA53000.conjecture.R1.H2.R2.H3.R1.H1.lean)
is on upstream main with Git blob `4dfdd15bc6c5`. It supplies an
explicit prime offset for each square. This is separate from the
earlier interval covered by #150920.

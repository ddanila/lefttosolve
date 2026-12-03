# A402275

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/59334) asks for arbitrarily late maximal prime clusters of span greater than 111, with every internal gap at most ten. An [open PR](https://github.com/lefttosolve2/open-math-agents/pull/148548) includes a reduction. [OEIS A402275](https://oeis.org/A402275)

Exact trial division confirmed the 25-prime cluster from 331 to 467, with neighboring primes 317 and 479. A shorter witness is the sequence of offsets from 331 below.

    0, 6, 16, 18, 28, 36, 42, 48, 58, 66, 70, 78, 88, 90, 100, 102, 112

The offsets all give primes at base 331. The tuple is admissible. For primes q≤17, the residue −331 is omitted because all the witness primes exceed q. For q>17, there are fewer offsets than residue classes. The Hardy–Littlewood prime-tuple conjecture would give arbitrarily large bases for this tuple. Any intervening primes can only split gaps, so all 17 primes must belong to one maximal cluster of span at least 112. Arbitrarily large prime gaps exist by the factorial construction, so each maximal cluster is finite and arbitrarily large bases yield arbitrarily late clusters.

Unconditionally, the claim would force at least one of the gaps 2, 4, 6, 8, or 10 to occur infinitely often, by taking a gap from each such cluster after 2 and applying the pigeonhole principle. The finite witness does not give a route to that recurrence.

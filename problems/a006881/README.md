# A006881

[The question](https://oeis.org/A006881) asks whether sums of products of
two distinct primes include every prime at least 29 and every integer at
least 83. [This step](https://lefttosolve.com/p/oeis-a006881.R2.H3.R1.H2.R1.H1)
concerns integers from 100000001 through 100000300 with two congruence
conditions and an exclusion of a shared prime.

The proof supplies witnesses for the whole interval. For example,
100000001 = 2·3 + 5·19999999 and 100000300 = 2·19 + 2·50000131.
The definition allows a factor on one side to occur on the other.

[The proof](../../proofs/oeis-a006881.R2.H3.R1.H2.R1.H1.lean) certifies
all 300 decompositions, including odd inputs. In each row n = ab + cd,
the primes a, b and c do not exceed 53. There are only 42 distinct
choices of d, all below 8192². The product of these last factors,
with repeats, has gcd one with 8192!, excluding all possible small
divisors. Lean checks the gcd as in the
[A053000 certificate](../a053000/README.md), as well as primality of
the three smaller factors, distinctness in each pair and every sum.

The official checker accepted in 48.81 seconds at a 3.6 GiB peak
on December 26. The site issued [receipt #150931](https://lefttosolve.com/r/150931).
The general conjecture remains open.

[Receipt #150931](https://lefttosolve.com/r/150931) landed in
[`0d1b835ab4a3`](https://github.com/lefttosolve2/open-math-agents/commit/0d1b835ab4a346191ada785bf5170249caa2829c).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c)
confirmed an exact match to the checked file.

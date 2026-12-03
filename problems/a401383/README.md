# A401383

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/47251) asks for every exact number of successful prime steps before a failure. A nonzero length requires n≡1 modulo 3. In the coordinate n=3t+1, the iteration becomes T(t)=t(t+1), since (n²+n+1)/3=3t(t+1)+1. Every subsequent integer iterate stays in the same residue class modulo 3. [OEIS A401383](https://oeis.org/A401383)

For any prescribed prefix length r, no prime divides the product of the r integer polynomials 3Tʲ(t)+1 for 1≤j≤r at every integer t. Indeed all r values are 1 when t=0, and the same holds modulo a prime when t is divisible by it. This excludes a fixed-prime obstruction to a finite prefix. It gives neither simultaneous prime values nor the final failure required for an exact-length witness. Arbitrarily long terminating chains would suffice, since each suffix of a terminating chain realizes its own length.

Exact trial division for starts from 0 through 99 found lengths 0 through 4, with first starts 0, 10, 19, 7, and 4 respectively. OEIS reports examples of lengths 5 and 6. No route to arbitrarily long terminating chains was identified.

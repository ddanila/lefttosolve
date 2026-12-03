# A401148

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/133632) asks for infinitely many primes p in four-term prime progressions of even spacing d with p+d<d²<p+2d. [OEIS A401148](https://oeis.org/A401148)

The first example, p=127 and d=12, belongs to a fixed family of admissible quadratics. Set d=6t and p=d²−d−5 for positive t. Then the four values are d²+jd−5 for j=−1,0,1,2. The interval condition holds since d>5. The discriminants of the quadratics in d are 21, 20, 21, and 24, all nonsquare, so substituting 6t preserves irreducibility over the rationals. For local admissibility, t=0 works modulo every prime other than 5. Modulo 5, take t=2, so d≡2 and d(d+j) is nonzero for all four j. Simultaneous prime values for these four quadratics would therefore imply the target infinitude.

An exact sieve over even d through 1,000 found 59 eligible pairs, with first p=127 and last p=978,917. It reproduced the first twelve source terms. In the fixed quadratic family the same scan found only d=12. The conditional construction leaves the unconditional claim open.

# A401476

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/35410) asks whether infinitely many prime exponents p give a primitive practical number 2^p−2. [OEIS A401476](https://oeis.org/A401476)

For a prime p>3 congruent to 2 modulo 3, practicality requires 4 or 10 to divide p−1. Indeed, 2^p−2=2(2^(p−1)−1) has exact 2-part 2 and exact 3-part 3. For the latter, 2^(p−1)−1=4^((p−1)/2)−1, and its quotient by 3 is a geometric sum congruent to (p−1)/2 modulo 3. The next prime factor exists because 2^p−2>6. The Stewart–Sierpiński criterion requires that factor to be at most σ(6)+1=13. The orders of 2 modulo 5, 7, 11, and 13 are 4, 3, 10, and 12 respectively. The orders divisible by 3 cannot divide p−1, leaving 4 and 10. [Practical-number criterion](https://publi.math.unideb.hu/paper/1792/download/10_5486_PMD_2013_5428.pdf#page=2)

Exact trial factorization for prime exponents through 43, followed by the criterion on both the original number and the quotients by repeated prime factors, gave primitive cases 2, 3, 5, 11, 17, and 29. The congruence condition eliminates some exponents but leaves infinitude open.

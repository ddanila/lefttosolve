# A401045

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/36085) asks for infinitely many square roots k whose square is p+(p+6) for two primes. The square is even, so k=2m and the prime pair must be 2m²−3 and 2m²+3. [OEIS A401045](https://oeis.org/A401045)

For m>2, the pair can be prime only if 5 divides m and 3 does not. Modulo 5 a nonzero square is 1 or 4, forcing one of the numbers to be divisible by 5 and greater than 5. Modulo 3 both numbers are divisible by 3 if m is divisible by 3. The exceptional m=2 gives the pair 5,11.

After substituting m=5u the two polynomials 50u²−3 and 50u²+3 are irreducible over the rationals. Their product has no fixed prime divisor. At modulus 3 take u=1, and for every other prime take u=0 so the values are ±3. Thus an infinitude result would be an instance of simultaneous prime values for two admissible irreducible quadratics. In particular it would imply infinitely many primes of the form 2m²+3.

Exact trial division for 2 ≤ m ≤ 5,000 found 51 roots k, beginning 4, 10, 110, 220, 250 and ending at 9,950. No unconditional route to infinitude was found.

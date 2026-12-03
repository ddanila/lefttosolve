# A234470

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/25534) specifies exactly ten exceptions to the existence of positive k and m > 2 with k+m=n and prime partition number p(k+φ(m)/2). [OEIS A234470](https://oeis.org/A234470)

For a witness, write j = k+φ(m)/2. Since φ(m)² ≥ m/2, we have m ≤ 8j² and n ≤ j+8j². The totient bound follows from the factorization of φ(m)²/m. Each exact prime power q^e contributes q^(e−2)(q−1)², which is at least one for odd q and at least one-half for q=2. Thus any one index with prime p(j) can serve only finitely many totals n. Eventual coverage would imply infinitely many prime partition numbers.

To check the exceptions, compute p(j) by the standard ascending-part dynamic program and determine primality by trial division. For each n from 4 through 160, test all indices j = n−m+φ(m)/2 with 3 ≤ m < n. The only failures were 27, 34, 50, 61, 74, 78, 115, 120, 123, and 127. The finite exceptions are confirmed, but no uniform route to coverage was found.

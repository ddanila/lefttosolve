# A396081 screening

The [merged statement #35930](https://github.com/lefttosolve2/open-math-agents/pull/35930) asks for infinitely many primes (p\) for which the term at (2p\) in the [gcd recurrence A381466](https://oeis.org/A381466) is below (2p\).

For an odd prime (p\), let (r<2p\) be the last division step, with divisor (d>1\), and write (r=dk\). Such a step exists because index 2 is a division step. Summing the consecutive additions after (r\) yields
[
a(2p-1)=k+p(2p-1)-r(r+1)/2.
]
The term at (2p\) is below (2p\) exactly when this preceding value is even or a multiple of (p\). Since (0<k<p\), divisibility by (p\) is equivalent to (d(r+1)\equiv 2\pmod p\), by multiplying the formula by 2 and cancelling (k\) modulo (p\).

If (d=2\), the preceding value simplifies to (p(2p-1)-2k^2\), which is odd and nonzero modulo (p\). This case always gives an addition at (2p\). If (d=4\) and (k\) is odd, the preceding value is even, giving a division at (2p\).

An exact sieve and recurrence scan over (p\le 1{,}000{,}000\) found 21,142 divisions, all with divisor 2, and 57,356 additions. The largest sampled division prime was 999,983. The criterion above does not yet show that the last division step has a qualifying form for infinitely many primes.

# A277312 prime-square minima

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/35049)
asks whether infinitely many primes `p` have `p²` as the least positive
solution of `x - λ(x) = p`. [OEIS](https://oeis.org/A277312)

For odd `p`, any solution is odd: `λ(x)` is even for `x > 2`,
because the unit -1 has order two. The smaller inputs give no solution
for odd `p`. For an odd prime power `x = q^e`, one has
`x - λ(x) = q^(e-1)`, so the only prime-power solution is `p²`.

If an odd `x` has at least two distinct prime factors, `λ(x)` is
the least common multiple of the even totients of its prime-power
factors. The least common multiple is at most half their product.
Thus `λ(x) ≤ φ(x)/2 < x/2` and any such solution lies in
`p < x < 2p`. Conversely, any solution there beats `p²`.
The conjecture is therefore equivalent to infinitely many odd primes
having no such short-range witness. For example, if `q ≥ 5` and
`p = 2q+1` are both prime, `x = 3q` is a witness since
`λ(3q) = q-1`.

An exact smallest-prime-factor sieve scanned the odd integers below
200,000 with at least two distinct prime factors. For each integer it
computed the least common multiple of the prime-power totients and
recorded the first witness for each prime difference up to 100,000.
Among the 9,592 primes through that cutoff, 4,800 have a short-range
witness and 4,792 have their square as the minimum, including the
directly checked case `p = 2`. The first ten minima agree with OEIS.
A uniform argument giving infinitely many missing witnesses remains open.

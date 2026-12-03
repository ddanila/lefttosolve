# A353757 no-zero screen

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/65948)
compares `f(σ(n))` with `f(n)`, where `f` is the totient times the
previous-prime transform. Let `r_p` denote the preceding prime for
`p>2` and set `r_2=1`. Then the contribution to `f(n)` from a
prime power `p^e` is exactly `p^(e-1)*(p-1)*r_p^e`.

In particular, `f(n)` is a power of two exactly when
`n=2^a` or `n=3*2^a`. Any prime factor at least five contributes
an odd preceding prime, and a second factor of three contributes
a factor of three through the totient.

This excludes a zero in that entire class for `n>1`. For
`n=2^a` the odd number `σ(n)=2^(a+1)-1` would have to be 1 or 3
to give equality. The only positive `a` to check is 1, and
`f(2)=1` while `f(3)=4`. For `n=3*2^a`, the divisor sum is
`4*(2^(a+1)-1)`. Its odd part would likewise have to be 1 or 3,
which leaves `a=0,1`. Directly, `f(3)=4` and `f(4)=2`,
while `f(6)=4` and `f(12)=8`.

An exact smallest-prime-factor sieve evaluated both sides through
200,000, factoring divisor sums up to 833,280. It reproduced the
first twelve OEIS differences and found equality only at 1.
The general collision exclusion remains open. [OEIS entry](https://oeis.org/A353757)

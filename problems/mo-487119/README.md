# A factor bound for [MathOverflow 487119](https://mathoverflow.net/questions/487119)

Let n be an odd composite and p its least prime factor, with p ≥ 11.
Suppose the second coordinate of the simultaneous recurrence ends at n.
Then **another prime q dividing n** satisfies

    p < q ≤ p · max(80000, 4 log p).

The more useful finite version uses any integer t for which the product
of primes up to t exceeds p−1. It gives a q satisfying both

    p < q ≤ (2t−1)p
    p ≤ dt whenever d ≥ 0 is an integer and 2p divides q+d.

For example, t = 11 works through p = 2310 since 2·3·5·7·11 = 2310.
It bounds q by 21p and rules out factors less than p/11 below any
multiple of 2p as the required witness. If there are several other
factors, only one of them must satisfy both tests.

[Blocks.lean](Blocks.lean) proves these statements as `logarithmic`
and `cutoff`. The file includes the [definition](https://github.com/lefttosolve2/open-math-agents/blob/74282e4e35212598577523329b1f247d87875e07/statements/mo-487119.lean)
and uses the [R3 walk lemma](https://github.com/lefttosolve2/open-math-agents/blob/74282e4e35212598577523329b1f247d87875e07/reductions/mo-487119.R1.H2.R1.H2.R3.lean)
of @Ha-Yo-Han following @Stackcalw. Lean 4.33.1 checked the file with
warnings as errors. The axiom audit of `logarithmic` and `close_power`
returned only propext, Classical.choice and Quot.sound.

## The first collision

The scalar walk starts at W(0) = 1 and adds 1 + gcd(W(j), n).
By the R3 lemma, a pass requires 2n−1+W(j) coprime to 2j+1 for
every j < n−1. Write p = 2a+1 and n = pm. While the gcd behaves as
it would for p alone, the walk is

    j = b(a+1)+i,    W(j) = 2pb+2i+1,    0 ≤ i ≤ a.

At i = a the gcd should be p. Divide the test value by p there before
checking coprimality with m. This allows repeated factors of p in n.

Choose an odd prime ℓ ≤ p/2 not dividing p−1. First solve
2n−1+b(p−1) ≡ 0 modulo ℓ for b, then 2j+1 ≡ 0 modulo ℓ for i.
Both residues can be taken below ℓ. The first expression is precisely
the difference of the two arguments of the required coprimality test.
Thus if all tested positions through block b were clear, the test
would fail. Some tested position shares a prime q with m.

Interior positions are never multiples of p. At a block end the divided
value is 2b+1 < p. Consequently q differs from p and is at most (2ℓ−1)p.
If q+d is a multiple of 2p with dℓ < p, any visited multiple hq would
have h < ℓ. Adding hd puts it strictly between successive multiples of
2p, yet h(q+d) is divisible by 2p. This proves the excluded intervals.
The file also checks n = 13·19 using just the first two blocks modulo 5.
The walk skips 19 between 13 and 27.

## Choosing the test prime

If 2t ≤ p then some prime up to t fails to divide p−1 by the primorial
hypothesis. Otherwise choose the odd one of a−1 and a−2. Its least
prime factor cannot divide 2a, since it would then divide 2 or 4.
Both cases give an admissible ℓ ≤ t.

For the logarithmic estimate use x = max(40000, 2 log p).
Mathlib's `Chebyshev.theta_ge'` gives θ(x) > x/2 on this range
after bounding log x by 10 + √x/50. As θ(x) is the logarithm of the
primorial at ⌊x⌋, the finite result applies.

## Remaining case

A qualifying cofactor can change the walk before the forced failure.
The proof gives no contradiction after that first change. It does not
resolve the full [A174734](https://oeis.org/A174734) test and has not
been submitted as a solution.

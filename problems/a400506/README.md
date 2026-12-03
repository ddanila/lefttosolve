# A400506

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/45718) asks for least divisors a(n) and b(n) yielding a prime difference and sum with the complementary divisor of the primorial, respectively. It also asks for a(n)+b(n)<2pₙ and for the ratio of the partial sums of a(n) to the partial sums of pₙ to tend to zero. [OEIS A400506](https://oeis.org/A400506) · [OEIS A295741](https://oeis.org/A295741)

For a divisor d of the primorial P, d and P/d are coprime. Each prime q≤pₙ divides exactly one of them, so neither their sum nor their difference is divisible by q. Thus an integer candidate greater than one is prime if it is less than the square of the next prime. For large n the primorial grows beyond the useful range of this test for small d. Conversely, to disprove the strict mean bound for any fixed n, it suffices to classify the prime candidates for d<2pₙ. Any pair satisfying the bound must occur within that divisor range.

Exact trial division in that finite range verified the first eleven indices, through pₙ=31. The least difference divisors, with the stipulated initial value, were 1, 1, 1, 2, 1, 1, 2, 2, 2, 3, 2. The least sum divisors were 1, 1, 1, 1, 1, 2, 5, 6, 10, 2, 1. Both the strict bound at every index and the limiting assertion remain open.

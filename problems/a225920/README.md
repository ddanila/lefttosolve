# A225920

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/71004) asks for a linear recurrence with rational coefficients. An [open proof PR](https://github.com/lefttosolve2/open-math-agents/pull/130505) already addresses it. The [OEIS discussion](https://oeis.org/A225918) reports no recurrence of order below 50.

Let sₙ be the sum of the block ending at aₙ, with s₁ = 1 for the initial comparison. Minimality at each step gives 0 < sₙ₊₁−sₙ ≤ 1/(aₙ₊₁+5). Integral comparison gives sₙ₊₁ ≤ log((aₙ₊₁+5)/(aₙ+5)), so aₙ+5 grows by at least a factor e at every step. Thus the increments are summable, the limit L of sₙ exists, and L−sₙ is O(1/(aₙ+5)).

The other integral bound is log((aₙ₊₁+6)/(aₙ+6)) ≤ sₙ₊₁. The difference between the two logarithms is O(1/(aₙ+5)). Therefore the logarithm of the ratio (aₙ₊₁+5)/(aₙ+5) differs from L by a summable sequence. Telescoping and exponentiating gives aₙ+5 asymptotic to C·Rⁿ for positive C and R = exp(L). Any rational linear recurrence would force R to be an algebraic number, by dividing the recurrence by aₙ and taking limits. These bounds leave the recurrence question open.

Direct rational summation gave the first eight terms 1, 13, 48, 150, 447, 1312, 3831, and 11167.

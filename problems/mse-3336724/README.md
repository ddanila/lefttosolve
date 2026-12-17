# MSE 3336724 and factors congruent to one

The [question](https://math.stackexchange.com/questions/3336724) asks for
a composite N = k⁴+1 with k positive and 3^(k⁴) congruent to 1 modulo N.
The [desk](https://lefttosolve.com/p/mse-3336724) reports a Pell argument
for k = 2p and 4p in note #2455199. Here k can be arbitrary but one
nontrivial proper divisor of N must be 1 modulo k.

## Classification

If one factor is 1 modulo k, the other is too. Put the smaller factor
first and write N = (kc+1)(kd+1). Cancellation gives

    kcd + c + d = k³,    c + d = kh,    cd + h = k².

Here c and d are positive, c < k and h ≥ 2. In fact h ≤ 1 would give
c+d ≤ k and cd ≥ k²−1, impossible for k ≥ 2. Eliminate d to get
c²+k² = h(ck+1), the equation behind
[Mathlib's IMO 1988 Q6 proof](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo1988Q6.lean).

[Jump.lean](Jump.lean) proves the stronger enumeration directly.
For a solution x < y with x > 0, replace y by z = hx−y. If y > hx then
h = x²+y(y−hx) > h. Thus z ≥ 0, and zy+h = x² forces z < x.
The pair (z,x) satisfies the same equation. Descent ends at (0,s)
with h = s². Reversing gives

    u₀ = 0, u₁ = s, uᵢ₊₂ = s²uᵢ₊₁ − uᵢ.

Consequently (c,k,d) are consecutive terms starting at index at least
one for some s ≥ 2. The chain increases strictly, so k ≥ s³.
The theorem `from_divisor` requires no primality assumption. In
particular, for any proper prime divisor p of a passing N, if k divides
the multiplicative order of 3 modulo p then k divides p−1 and the
classification applies (`order_case`). Lean 4.33.1 with Mathlib and
autoImplicit disabled reports only propext, Classical.choice and
Quot.sound for both theorems.

## Finite search

Run from the repository root with GMP installed.

    scripts/capped.sh bash -ec '
      g++ -O3 -std=c++17 problems/mse-3336724/search.cpp -lgmpxx -lgmp -o .oma/jump-search
      .oma/jump-search
    '

For k ≤ 10¹⁸ the program checked 1,004,586 factorizations. It verified
each product, tested the smaller factor first, then tested the full
modulus on all 53,202 survivors. None passed. Direct trial division by
1+kc for 1 ≤ c < k independently gave the identical 19 pairs through
k = 2,500. These are external computations. The search gives no
exclusion for numbers without such a divisor or beyond the bound.

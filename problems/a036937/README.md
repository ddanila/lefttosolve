# A036937 proper prime powers

The [reduction](https://github.com/lefttosolve2/open-math-agents/pull/142972) asks for a count bound at every digit length `n > 100`. If `A` is the set of numbers below `10^n` with exactly `n` decimal digits, all 2 or 3, the target bounds the number of elements of `A` of the form `p^e` with prime `p` and `e ≥ 2` by

```text
2^((n + 2) / 3) + 4*n*10^((n + 4) / 5)
```

All divisions here are natural-number divisions.

## Cubes

An even exponent gives a square, and neither 2 nor 3 is a square residue modulo 10. For the exponent 3, the base cannot be 2 or 5 because their cubes do not lie in `A` when `n > 100`. Thus the base is a unit modulo 10.

Put `k = (n + 2) / 3`. Every possible cube base is below `10^k`, since `3*k ≥ n`. Map each cube to its last `k` digits. If two suffixes agree, then `10^k` divides

```text
x^3 - y^3 = (x - y)*(x^2 + x*y + y^2)
```

for the two bases `x,y`. When both bases are units modulo 10, the second factor is coprime to 10. This follows by checking their last digits in `{1,3,7,9}`. It is therefore coprime to `10^k), so `10^k` divides `x - y`. Both bases lie in `[0,10^k)`, which forces equality. The suffix map is injective into the length-`k` words on two digits, giving at most `2^k` cubes.

In Lean, `Nat.ofDigits_append` applied to the take/drop decomposition gives congruence modulo `10^k`. Use the integer factorization identity and `Int.dvd_of_dvd_mul_left_of_gcd_one` for cancellation.

## Higher odd powers

For `e ≥ 5`, put `k = (n + 4) / 5`. Then `e*k ≥ n`, so `p^e < 10^n` forces `p < 10^k`. Also `e < 4*n`, because `p ≥ 2` and `2^(4*n) = 16^n > 10^n`. The higher powers lie in the image of the corresponding finite rectangle of exponent and base pairs. Its cardinality is `4*n*10^k`.

## Screening evidence

An exact scan of lengths 1 through 15 found only `32 = 2^5` among proper prime powers using digits 2 and 3. Unit cube injectivity also passed exhaustive checks modulo every power of 10 through 100,000. The inequalities above give the route for the unrestricted range. Lean verification remains pending.

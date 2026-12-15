# The two-and-three case of the suffix 04

For nonnegative a and b the equation

    x² = 4 + 2·10^a + 3·10^b

has exactly four exponent pairs. They are (0,0), (0,1), (1,2) and (3,2), with positive roots 3, 6, 18 and 48 respectively. This includes coincident exponents. In particular no large exception in either digit-sum branch can have a product of the form 2·10^i + 3·10^j. Multiplying that product by 100 and adding four gives the square of 50k ± 2.

Run [verify_23.py](verify_23.py) for the finite calculations. This is an argument for one family within the two open digit-sum hypotheses.

## Initial sieve

For periods 60, 420 and 960 test all pairs against several primes dividing 10^L−1. For the last two periods it suffices to lift the survivors modulo 60. The script proves by enumeration that the survivors modulo L reduce to the four stated pairs modulo L/2. These four pairs are distinct modulo 30. Since gcd(210,480) = 30, the seed (A,B) is the same at both periods. Thus 3360 = lcm(210,480) divides both a−A and b−B.

Unless the pair itself is a seed, write the differences as 2^k u and 2^k v with k ≥ 5, at least one of u,v odd and 105 dividing each. Zero differences are allowed. For any r dividing 105 put t = 10^(r·2^k). Division by r preserves parity and acts as multiplication by r modulo 4 and 8.

## Linear and quadratic moduli

Set X = 2·10^A and Y = 3·10^B. Modulo t+1 the right side is C = 4 + (−1)^u X + (−1)^v Y. Except for C in {5,−1,32}, the script finds an r for which the Jacobi symbol (C / (t+1)) is −1. This covers 144 of the 192 combinations of seed and residues of u,v modulo 8.

In the exceptional cases u is odd. Modulo M = t²+1, the right side has the form g(c+sd·t), with g equal to 1 or 2 and s positive if ri ≡ 1 modulo 4 and negative otherwise. The table gives (c,d,i) after extracting g.

| Condition | g | (c,d,i) |
| --- | --- | --- |
| C = 5, v ≡ 0 modulo 4 | 1 | (7,2,u) |
| C = 32, v ≡ 0 modulo 4 | 2 | (17,1,u) |
| C = 32, v ≡ 2 modulo 4 | 2 | (−13,1,u) |
| C = −1, u ≡ v modulo 4 | 1 | (4,5,u) |
| C = −1, u ≠ v modulo 4 | 1 | (4,1,v) |

Put D = (dt+sc)/h, where h = 4 if c = 4 and h = 1 otherwise. Then D is positive and odd. The Jacobi symbols of −1 and 2 modulo M are both 1 since M ≡ 1 modulo 8. Thus (D / M) is nonnegative. By reciprocity (M / D) is nonnegative as well. Multiplying by d² preserves nonnegativity, but d²M ≡ c²+d² modulo D. For each of these 40 cases the script finds an r making (c²+d² / D) negative.

Both checks run over complete cycles. For a fixed numerator N, its Jacobi symbol at an odd denominator depends only on the denominator modulo 4|N|. The script starts at 10^32 modulo 4h|N| and squares until a state repeats, using h = 1 in the first test. Including h in the modulus makes division by h valid.

## Quartic modulus

The last eight cases have A = B = 0, u odd and v ≡ 2 modulo 4. Set M = t⁴+1. Below, multiplying the original square by t² produces a residue F modulo M, so (F / M) ≥ 0. Since M ≡ 1 modulo 4 and F is odd and positive, (M / F) ≥ 0.

* If uv ≡ 2 modulo 8, choose r with ru ≡ 3 and rv ≡ 6 modulo 8. Then F = 4t²−2t+3 and 64M ≡ −8D modulo F for D = 5t−11. Since F ≡ 3 modulo 8, (−8 / F) = 1. Thus (D / F) ≥ 0 and D ≡ 1 modulo 4 gives (F / D) ≥ 0. But 25F ≡ 449 modulo D. Since 10^32 ≡ 1 modulo 449, reciprocity gives (449 / D) = (−6 / 449) = −1.
* If uv ≡ 6 modulo 8, choose r divisible by 3 with ru ≡ 7 and rv ≡ 2 modulo 8. Then F = 4t²+2t−3 and 64M ≡ −112D modulo F for D = t/2−1. Here F ≡ 1 modulo 4, and t ≡ 1 modulo 7 since 10^96 ≡ 1 modulo 7. Hence (−112 / F) = (F / 7) = (3 / 7) = −1. This forces (D / F) ≤ 0. Yet (D / F) = (F / D) = (17 / D) = (D / 17) = (8 / 17) = 1, using t ≡ 1 modulo 17.

Both contradictions are independent of the sizes of the exponents.

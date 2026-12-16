# A087597 R1.H2 — obstruction through block width 210

[H2](https://lefttosolve.com/p/oeis-a087597.R1.H2) asks for a seed. This
excludes small seeds only. Desk note 1066257 already discusses the constant
case and widths through 60. See also 1179173 for a denominator-based search.

## Leading digits

Read the lists least significant first. Put V = b :: v, H = b :: hi,
w = length V, q = 10^w, U = q−1, m = length lo + length (a :: mid).
Use brackets for decimal value, D for adjacent absolute differences and C
for cyclic adjacent absolute differences. The leading coefficients in q^k,
after dividing by 10^m, are

    A = [H] + [V]/U    = di²/(2 U² 10^m)
    E = [D(H)] + [C(V)]/U = dj²/(2 U² 10^m).

Indeed both digit values are quadratics in q^k by geometric summation.
Each repeated block ends against the same following digit even at the last
copy, and its first digit also replaces the same digit at the preceding
boundary. Thus differences repeat cyclically. The fixed high part starts
at position m+2wk and the upper copies at m+wk. Three distinct samples
identify the quadratics with the triangular formulas. Both reduced
denominators divide U, so are prime to ten. Every other prime occurs to
even denominator exponent on the right.

## Constant upper block

If V repeats h, then E = [D(H)] > 0. Remove the maximal run of s ≥ 1 low
digits h from H, leaving value z with z mod 10 ≠ h. Then

    9A = 10^s (9z+h)
    E = 10^(s−1) W,   W mod 10 = |(z mod 10)−h|.

Consequently 10(9z+h) dj² = W (3di)². One of 2 and 5 fails to divide
the nonzero digit difference, so divides neither W nor 9z+h. Its exponents
have opposite parity. [Head.lean](Head.lean) checks this last arithmetic
implication only.

## Nonconstant upper block

Write [V]/U = r/c² in lowest terms. Its ordinary decimal expansion repeats
V in reverse order. The shortest width is the order of ten modulo c².
It suffices to visit c at that width, since repetition preserves the
fraction and its cyclic difference fraction. Multiplication by ten rotates
the digits. Taking differences commutes with rotation and reversing the
reading direction only shifts which endpoint indexes a difference after
reversal. Rotations preserve the reduced denominator since ten is a unit
modulo U.

For each width up to 210, take all c > 1 dividing the largest square root
of a square divisor of U. At first occurrence, enumerate the reduced
residues modulo c² up to rotation. Of 262 orbits for 15 roots, six are
constant. Eight have difference periods impossible for a nontrivial square
denominator dividing U. The remaining 248 fail the exact denominator test
U/gcd(U,[C(V)]). A denominator of one would survive the test.

## Reproduction

From the repository root with PARI/GP and Python 3, run

    scripts/capped.sh gp -s 256M -fq problems/a087597/verify.gp
    scripts/capped.sh python3 problems/a087597/periods.py

The [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt)
supplied factor hints. GP checks all 210 products and proves primality
of all 659 distinct factors. Python prints width, root, orbit count,
constant count, period failures and remaining denominator failures.
These are computational checks outside Lean. A new search should target
a new denominator with order above 210 or a different construction.

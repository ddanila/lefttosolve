# A282349

[Pollock’s conjecture](https://oeis.org/A282349) asks whether every nonnegative integer is a sum of seven octahedral numbers, allowing zeros. The upstream tree already covers 0 through 2000.

## An explicit family

Write O(t) = (2t³+t)/3. For any center a and displacement x ≤ a,

    O(a+x) + O(a−x) = 2O(a) + 4ax².

Following the pairing idea in [Brady](https://arxiv.org/abs/1509.04316), take three pairs at one center. The [Lean proof](../../proofs/oeis-a282349.R1.H2.R1.H2.R1.H1.lean) represents every

    6O(a) + O(t) + 4ar

with 0 ≤ r ≤ a², r indivisible by four and r ≢ 7 modulo eight. Legendre gives three displacements whose squares sum to r. The formal three-square theorem comes from [@xor2k’s A267534 proof](https://github.com/lefttosolve2/open-math-agents/blob/90c2dc661bd4598748173b413a52f71c44a7cfcf/proofs/oeis-a267534.lean).

## Counting distinct values

The [reduction](../../reductions/oeis-a282349.R1.H2.R1.H2.R1.lean) chooses the largest power of two q with 896q³ ≤ N, for N ≥ 896. Set a = 4q. Choose 0 ≤ t < 8q and r = 8j + b with 0 ≤ j < 2q² and b in {1,2,3,5,6}. Every value is at most 896q³. Equality of two outputs forces 16q to divide the difference of the octahedral numbers. After multiplying by three, this difference factors as the difference of the indices times an odd integer. Thus the indices coincide, and so do the parameters r.

This gives 80q³ distinct values, more than N/90 since N < 896(2q)³. The remaining claim H2 asks for representations above 2000 outside the family for every possible center. The count alone does not settle it.

## Testing a half-unit shift

The [direct enumeration](centers.cpp) allows three pairs with index sums a, a, c and a free seventh term. Equal centers (c = a) leave exactly 1,368 gaps in [2,001, 20,000,000], the last at 2,354,818. Allowing c = a−1 or a+1 fills every gap in that interval. This is a finite C++ check, separate from the Lean density theorem. It leaves the unrestricted tail open.

For a pair of index sum a and absolute difference x, the pair contributes (a³+2a+3ax²)/6. Thus a possible next proof target is to find nonnegative integers a,c,t,x,y,z satisfying

    6n = 2a(a²+2) + c(c²+2) + 3a(x²+y²) + 3cz² + 6O(t),

with |a−c| ≤ 1, x,y ≤ a of the same parity as a, and z ≤ c of the same parity as c. The index pairs are (a±x)/2, (a±y)/2 and (c±z)/2. An argument for the shifts must account for the two-square condition on the residual after choosing z and t. Legendre's three-square theorem alone does not ensure this.

The replay uses the original polynomial directly. For fixed a the pair sum is minimized at the most balanced pair by convexity. The program enumerates the distinct six-term sums for equal centers, adds the seventh term, then checks only the gaps for a shifted pair. All indices considered are below 625, so the intermediate integer products fit signed 32-bit arithmetic.

From the repository root, run

```sh
scripts/capped.sh g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a282349/centers.cpp -o .oma/a282349-centers
scripts/capped.sh .oma/a282349-centers
```

## Bounding the exceptional set with prime centers

The H1 family misses at most O(N^(2/3) log N) positive integers up to N.
This argument is on paper. It does not show that the exceptional set is finite.

Take real X ≥ 64 and 6X³ ≤ n ≤ 7X³. For any prime p in [X, 21X/20],
we have 5p³ ≤ n ≤ 7p³. Fix b = n mod 32. Use all indices 0 ≤ t < p with

    O(t) ≡ b − 6O(p) − 4p (mod 32).

These occupy a single class modulo 32 since the odd factor in the difference
of the cubics makes O a permutation modulo 32. There are at least p/64
such indices. Their images O(t) modulo p form a set S_p of size at least
p/192 since a cubic over this field takes any value at most three times.

If n mod p belongs to S_p, choose a corresponding t. Then
n − 6O(p) − O(t) is divisible by p and congruent to 4p modulo 32.
Thus division by 4p gives an integer r congruent to 1 modulo 8.
It lies in [0,p²] since 6O(p) + O(t) ≤ 7O(p) ≤ 5p³ and 6O(p) ≥ 4p³.
H1 applies. As a finite check, for each prime from 65 through 2000 and
each b, we checked the image bound and the extreme r values for every
allowed t in the interval 5p³ ≤ n ≤ 7p³.

Write n = b + 32u and let M be the number of consecutive u in the block.
For each of the h primes define

    f_p(u) = 1_{(b+32u) mod p ∈ S_p} − |S_p|/p.

Each function has mean zero over a period p and absolute value at most
one. For distinct primes p and q, the Chinese remainder theorem gives
zero sum for f_p f_q over a period pq. Only the incomplete period can
contribute, by at most pq in absolute value. Expanding the square gives

    ∑_u (∑_p f_p(u))² ≤ Mh + h(h−1)(21X/20)².

For every missed n the squared sum is at least (h/192)². By the prime
number theorem h is asymptotic to X/(20 log X), so the missed count
is O(X² log X) after summing over the 32 choices of b. Cover [1,N]
by successive blocks with upper endpoints N, 6N/7, (6/7)²N, and so on,
absorbing the bounded initial range into the constant. The geometric
sum gives the claimed estimate.

The obstacle is a pointwise guarantee. Even one n avoiding every S_p
in its block can satisfy this estimate. A shifted pair could cover such
an n, but we still need the two-square condition above.

## Half-integer centers

[Half.inc](Half.inc) proves that seven terms suffice whenever

    2n = 2O(t) + a(a² + 5 + 8j),    a odd,    8j + 3 ≤ a²

for natural a, t and j. Legendre gives three squares summing to
8j + 3. Their roots are odd since the only possible square residues
modulo eight are 0, 1 and 4. Each absolute root x is at most a, so
the indices (a+x)/2 and (a−x)/2 are natural numbers. The pair satisfies

    6(O((a+x)/2) + O((a−x)/2)) = a(a² + 2 + 3x²).

Add the three pairs and O(t). For n = 2815 take a = 15, t = 10 and
j = 7. The roots 7, 3 and 1 give indices 11, 4, 9, 6, 8, 7 and 10.
Lean also verifies that **2815 is outside the earlier H1 family**.
In that test the old center must be below 9 and the seventh index below
17 by the cubic formula, leaving a bounded check.

Run `problems/a282349/check-half.sh` from the repository root with
Lean 4.33.1 and Mathlib on LEAN_PATH. The optional argument is the
upstream statement file. The script reuses the credited three-square
proof from H1. Both axiom reports contain only propext, Classical.choice
and Quot.sound.

## Independent pair sums

[dyadic.cpp](dyadic.cpp) tests n from 2001 through 20,000,000.
It groups six indices into three pairs and leaves the seventh free.
The first experiment permits each pair's index sum to be zero or a
power of two, independently. It misses 457 numbers from 2815 through
19764290. Adding the half-integer family above leaves 91 gaps.

A separate extension of the first experiment allows one pair's index
sum to be three times a power of two. This leaves **zero gaps** in the
tested interval, without using the half-integer theorem. Every pair
is enumerated up to interchange, with both indices bounded by the
largest t with O(t) at most the test limit. This finite check gives
no proof of coverage at unbounded scales.

```sh
g++ -std=c++17 -O3 problems/a282349/dyadic.cpp -o .oma/a282349-dyadic
scripts/capped.sh .oma/a282349-dyadic
```

## Comparable pair sums

[ratio.cpp](ratio.cpp) restricts the three positive index sums to
two powers of two and a third power of two optionally multiplied by
three. The ratio is the largest index sum divided by the smallest.
For 2001 ≤ n ≤ 300,000,000 the exhaustive results are

| Maximum ratio | Misses | First | Last |
| --- | ---: | ---: | ---: |
| 2 | 1,365,479 | 2200 | 299999914 |
| 3 | 1492 | 2816 | 299845842 |
| 4 | 1 | 7100 | 7100 |
| 6 | 0 | — | — |

The sharp uniform bound on this interval is **16/3**. The only possible
ratios are powers of two, three times a power of two, or a power of two
divided by three (allowing negative exponents). None lie strictly
between 4 and 16/3. For the sole exception at 4 use pairs (0,8), (3,3),
(13,19) and singleton 10. Their contributions are 344 + 38 + 6048 + 670
= 7100, and the index sums are 8, 6 and 32.

Convexity bounds the contribution at index sum s below by
2O(⌊s/2⌋), so the enumeration can stop once that exceeds the limit.
The first bitset collects all six-term sums. Shifting it by each
singleton contribution and taking the union gives the second bitset.
Only contributions at most the limit matter since all terms are
nonnegative.

For an infinite proof with ratio 4, dividing the three index sums by
their common power of two leaves two entries from {1,2,4,8} and a
third from {1,2,3,4,6,8,12}. Indeed at least one entry is odd, hence
at most 3. This reduces the choices of coefficients to finitely many
ternary quadratic forms. One still needs a uniform argument for the
scale, the singleton and the bounds on the three roots.

```sh
scripts/capped.sh g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a282349/ratio.cpp -o .oma/a282349-ratio
scripts/capped.sh .oma/a282349-ratio
```

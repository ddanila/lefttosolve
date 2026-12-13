# A280074 · Eight consecutive divisor sums of 270

For a positive integer $k$ write $D(k)=\sum_{d\mid k}\tau(d)$, where $\tau$
counts positive divisors. [A280074](https://oeis.org/A280074) asks whether
the first starts of runs of equal $D$ ever differ from the first starts
of runs of equal prime signatures, [A034173](https://oeis.org/A034173).
The listed minima agree through length seven.

The [reduction receipt](https://lefttosolve.com/r/91898) covers R2. H1 and H2
were checked locally against that parent. H3 remains open.

## A certified upper bound

The [eight-run proof](../../proofs/oeis-a280074.R2.H1.lean) certifies the
example reported by @wzwzwz9394 in [desk note #2444302](https://lefttosolve.com/p/oeis-a280074).
For $X=15629706728408103441368$ the factorizations are

| Offset from $X$ | Prime factorization |
| ---: | --- |
| 0 | $2^3\cdot68711\cdot245521\cdot115809964541$ |
| 1 | $3\cdot7^3\cdot123007\cdot123482560884923$ |
| 2 | $2\cdot5\cdot13^3\cdot711411321274834021$ |
| 3 | $31^3\cdot153059\cdot1216087\cdot2818657$ |
| 4 | $2^2\cdot3^4\cdot48239835581506492103$ |
| 5 | $17^3\cdot61\cdot64567\cdot807725180183$ |
| 6 | $2\cdot11^3\cdot37\cdot158686891875729521$ |
| 7 | $3\cdot5^3\cdot153581513\cdot271381738129$ |

Multiplicativity and $D(p^a)=(a+1)(a+2)/2$ give $10\cdot3^3=270$
at seven positions and $6\cdot15\cdot3=270$ at offset four. The
first and fifth terms have different numbers of prime factors without
multiplicity. Thus the first equal-sum eight-run begins at or before
$X$, and an equal-signature eight-run cannot start at $X$.

## Excluding eighth powers

The [reduction](../../reductions/oeis-a280074.R2.lean) uses the prime
assignment idea from the same desk note. An earlier equal-signature
eight-run contains a number congruent to 4 modulo 8 and a multiple of
8. Let $e$ be the exact exponent of 2 in that multiple. Every number
in the run then has a prime of exponent 2 and a prime of exponent
$e\ge3$. The latter eight primes must be distinct since no prime cube
can divide a positive difference at most seven.

If $e\ge8$, at least two of these primes are at least 17, and each
is at most 500 since $4\cdot501^8>X+7$. Let $p^8\mid t+d$ and
$q^8\mid t$ for such a pair with $1\le d\le7$. Choose a third prime
$r\ge5$ among the other six. The block contains both a multiple of
256 and a multiple of $r^8$, each within seven places of $t+d$.

The [CRT proof](../../proofs/oeis-a280074.R2.H2.lean) checks all 89
choices for the first prime, 88 for the second and seven gaps. The
modulus $M=(pq)^8\ge323^8$ gives at most 132 possible values of
$t+d$ in each case. Starting at the least nonnegative residue, the
checker adds $M$ until it passes the bound. Each candidate misses
at least one of the two required nearby multiples. This excludes
every $e\ge8$ in one calculation.

## What remains

H3 asks to exclude equal signatures for the remaining starts $1\le k<X$
with $3\le e\le7$ and the indicated prime assignments. This is still a
large finite problem. The earlier desk note reports further numerical
exclusions. The Lean proof does not rely on them. If H3 holds, the
equal-signature minimum either exceeds $X$ or is zero under the Lean
empty-set convention. No minimality proof for the mixed witness is needed.

## Reproduction

Run `python3 problems/a280074/generate.py` from the repository root with
Python 3 and GNU coreutils. GNU factor supplies candidate factors. The
generator reuses [the Lucas verifier](../a236442/lucas.lean.in) with 72
bits of recursion fuel. Lean verifies the factorizations and primality.
The CRT proof checks both congruences for each proposed modular inverse.
Run the platform checker on R2 first and stage that exact reduction
alongside the upstream statement before checking each child.

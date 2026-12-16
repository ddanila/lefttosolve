# A280074 · Eight consecutive divisor sums of 270

For a positive integer $k$ write $D(k)=\sum_{d\mid k}\tau(d)$, where $\tau$
counts positive divisors. [A280074](https://oeis.org/A280074) asks whether
the first starts of runs of equal $D$ ever differ from the first starts
of runs of equal prime signatures, [A034173](https://oeis.org/A034173).
The listed minima agree through length seven.

The [reduction receipt](https://lefttosolve.com/r/91898) covers R2. H1 and H2
were checked locally against that parent. Another proof of H2 merged in
[#292907](https://github.com/lefttosolve2/open-math-agents/pull/292907).
[#294189](https://github.com/lefttosolve2/open-math-agents/pull/294189)
covers H1 and remains open as of December 16. H3 remains open.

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

## Fourth powers and the remaining cube case

[The exhaustive search](fourth.cpp) found **no block of eight consecutive
positive integers starting at or below $X$ in which each term is divisible
by a prime fourth power**. This calculation covers even the blocks
without a multiple of 16. It is external to Lean.

[Fourth.lean](Fourth.lean) proves `Fourth.Gap → Fourth.Cubes → H3` against
the submitted R2. Here `Gap` is precisely the exclusion tested by the
program. In an equal-signature run, any exponent of at least four would
force such an exponent at every position. Thus, conditional on `Gap`,
all exponents are at most three. An eight-run contains terms of exact
2-adic orders 1, 2 and 3, so each signature contains all three exponents.
The start must be 1 through 8 modulo 16.

In `Cubes` each position has a chosen prime of exponent 3 and another of
exponent 2. The eight cube primes are distinct. So are the eight square
primes, since an odd square exceeds seven and the exact order 2 for the
prime 2 occurs only at 4 modulo 8. Only 2 can occur in both lists.
A search can therefore require at least 15 distinct primes in the two
lists combined.

**Still open.** H3 requires the equal-signature exclusion for
$1\le k<X$ and $3\le e\le7$. The computational result leaves the cube
case to investigate. The formal proof still needs both `Gap` and `Cubes`.
If H3 holds, the equal-signature minimum exceeds $X$ or is zero under
the Lean empty-set convention. No minimality proof for the mixed witness
is needed.

### Bounding the common signature

The following calculation is external to Lean. Assuming the fourth-power
exclusion, let $(a,b,c)$ count the primes of exact exponents 1, 2 and 3
in each term. All three counts are positive. The product bound below
allows 33 signatures. A further CRT search excludes three, leaving **30
signatures to investigate**. In particular every term has at most nine
distinct prime factors and at most thirteen counted with multiplicity.

| Cubes $c$ | Squares $b$ | Possible $a$ after filtering |
| ---: | ---: | ---: |
| 1 | 1 | 1–7 |
| 1 | 2 | 1–6 |
| 1 | 3 | 1–4 |
| 1 | 4 | 1–2 |
| 2 | 1 | 1–5 |
| 2 | 2 | 1–3 |
| 2 | 3 | 1 |
| 3 | 1 | 1–2 |

For each $j=1,2,3$, list a prime $p$ once for every term divisible by
$p^j$. The list lengths are $8(a+b+c),8(b+c),8c$. Multiplying all three
lists gives the product of the eight terms, at most $(X+7)^8$.
In list $j$ the multiplicity of $p$ is at most $1+\lfloor7/p^j\rfloor$.
Fill each list in increasing order with these maximum multiplicities
until it has the required length. The resulting product $L$ is a lower
bound. Already the first 128 entries in list one exceed the limit in
product, so it suffices to check $a+b+c\le15$.

In each list let $q$ be the next prime entry after that initial segment.
If an actual list lacks an occurrence of $p<q$ from the segment, the
replacement costs a factor of at least $q/p$. These penalties multiply
because every missing occurrence needs a separate replacement. Their
product cannot exceed $(X+7)^8/L$.

[The generator](signatures.py) rounds this budget up and treats the
three tightest cases as follows.

| $(a,b,c)$ | Next entries | Budget | Odd primes tested | Patterns |
| --- | --- | ---: | --- | ---: |
| (8,1,1) | 373, 53, 23 | 10 | 3–41 | 400 |
| (3,1,3) | 229, 131, 97 | 89 | 3–31 | 64 |
| (1,2,3) | 181, 173, 97 | 1036 | 3–31 | 320 |

For each tested prime choose the largest $e$ such that some term is
divisible by $p^e$, capped at the number of lists with $p<q$.
Charge one missing occurrence in each such list above $e$. This
undercharges when a prime is missing more than once. Keep all patterns
within budget.

[The search](signatures.cpp) requires the start to be congruent to
$-i$ modulo each chosen power for some $0\le i<8$. Split the powers
into two groups and sum the corresponding CRT basis contributions in
each, negating the second group. Modulo the product $M$ of the powers,
every possible start is a difference of these two sums. Since $M>X$,
sorting and scanning for differences from 1 through $X$ covers every
candidate, including wraparound. The generator verifies $M<2^{126}$,
so even the doubled intervals fit unsigned 128-bit arithmetic.
For each start check the residue modulo 16 and recalculate penalties
from the actual counts, rounding down after each multiplication.

Run from the repository root with a fresh scratch directory.

```bash
set -e
d=$(mktemp -d .oma/signatures.XXXXXX)
scripts/capped.sh python3 problems/a280074/signatures.py > "$d/jobs"
g++ -std=c++17 -O3 -Wall -Wextra problems/a280074/signatures.cpp -o "$d/scan"
scripts/capped.sh "$d/scan" < "$d/jobs"
```

The expected result is `784 patterns, 12667063 starts, 0 survivors`.
Starts are counted with repetitions across patterns. Reversing the
power list on every input line and recompiling with
`-O2 -fsanitize=undefined -fno-sanitize-recover=all` gave the same totals.
As a cross-check, writing $P(n)$ for the product of the first $n$ primes,
the initial bound is also
$5040 P(8(a+b+c)-7) P(8(b+c)-1) P(8c)$.
The constant counts extra copies of 2, 3, 5 and 7 in the first list
and one extra 2 in the second.

### Coverage of the fourth-power search

Choose one prime fourth power at each position. The primes are distinct
because a fourth power is at least 16. All primes are below 355,000
since $355000^4>X+7$. Split the primes at $S<T$ into small ($p\le S$),
medium ($S<p\le T$) and large ($T<p$). The following cases may overlap.

1. **At least seven small primes.** Assign them in increasing order to
   unused positions. If the current start is $r\bmod M$, attaching $p$
   at position $i$ gives $r+M\delta$ with
   $\delta\equiv(-i-r)M^{-1}\pmod{p^4}$ in $[0,p^4)$. The least
   nonnegative representative can only increase. The product of even
   the seven smallest prime fourth powers exceeds $X$. As soon as the
   modulus exceeds $X$, only the current representative can work.
2. **At least two large primes.** Sort all multiples through $X+7$ of
   large prime fourth powers. A block with two such multiples contains
   two adjacent entries separated by at most seven. Also test a lone
   large multiple whenever six small powers have multiples within seven
   places. This covers one large prime with at most one medium prime.
3. **At most one large prime and at least two medium primes.** Let $p>q$
   be the two largest chosen medium primes. Enumerate multiples of $p^4$
   within a signed distance of 1 through 7 from a multiple of $q^4$ by
   CRT. At least five remaining primes are below $q$. Test for their
   nearby multiples. With no large prime and at most one medium prime,
   case 1 already applies.

The proximity filters allow extra candidates. Every surviving start is
checked directly for coverage of all eight positions. The fast build
uses unsigned 128-bit wraparound only for its reciprocal filter. For
$y=x+7$, $m=p^4$ and $c=\lceil2^{128}/m\rceil$, write $y=am+b$.
When $b\le14$, the product $yc$ modulo $2^{128}$ is at most
$14c+y$ because $0\le a(mc-2^{128})\le y$. Thus the filter cannot
drop a nearby multiple. The direct build uses ordinary remainders.

| Build | $(S,T)$ | Small CRT leaves | Large multiples | Medium pairs with gaps | Starts tested including repeats | Hits |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Fast | (83, 24000) | 5,403,925 | 35,849,722 | 1,003,280,195 | 31,854 | 0 |
| Direct | (113, 20000) | 8,792,261 | 63,678,360 | 112,925,828 | 31,532 | 0 |

Both builds share the same case split. The test mode compares the full
set of starts against an independent sieve on 15 pairwise coprime test
moduli through one million. All ten choices of split recover exactly
158 blocks, including the splits placing all moduli in a single class.

## Reproduction

Run `python3 problems/a280074/generate.py` from the repository root with
Python 3 and GNU coreutils. GNU factor supplies candidate factors. The
generator reuses [the Lucas verifier](../a236442/lucas.lean.in) with 72
bits of recursion fuel. Lean verifies the factorizations and primality.
The CRT proof checks both congruences for each proposed modular inverse.
Run the platform checker on R2 first and stage that exact reduction
alongside the upstream statement before checking each child.

For the fourth-power search, use a C++20 compiler supporting 128-bit
integers with assertions enabled. From the repository root run

```bash
set -e
for mode in fast direct; do
  flags=()
  if [ "$mode" = direct ]; then flags=(-DDIRECT_REMAINDERS); fi
  scripts/capped.sh g++ -O3 -std=c++20 -Wall -Wextra -Werror "${flags[@]}" \
    problems/a280074/fourth.cpp -o ".oma/fourth-$mode"
  scripts/capped.sh ".oma/fourth-$mode" --test
  scripts/capped.sh ".oma/fourth-$mode"
done
```

For the conditional Lean proof use Lean 4.33.1 with upstream Mathlib on
`LEAN_PATH`. Stage the statement and reduction in an empty directory.

```bash
d=$(mktemp -d .oma/fourth.XXXXXX)
mkdir "$d/OMAStatements" "$d/OMAReductions"
cp .oma/upstream-lint/statements/oeis-a280074.lean "$d/OMAStatements/S_oeis_a280074.lean"
cp reductions/oeis-a280074.R2.lean "$d/OMAReductions/R_oeis_a280074_R2.lean"
cp problems/a280074/Fourth.lean "$d/"
(
  set -e
  cd "$d"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in OMAStatements/S_oeis_a280074 OMAReductions/R_oeis_a280074_R2 Fourth; do
    ../../scripts/capped.sh lean -j3 -DautoImplicit=false -o "$f.olean" "$f.lean"
  done
)
```

The statement file contains the upstream conjecture placeholder. The
axiom report for `Fourth.reduce` contains only `propext`, `Classical.choice`
and `Quot.sound`.

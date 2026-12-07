# A272615 descending digits

The target excludes $2^a-2^b\ge241$ with $1\le b\le a$ and digits
nonincreasing from the left in bases three and four. The fresh
upstream snapshot at 18:31 UTC contains the reduction at blob
d48baf068f85711a51a35884a40172e77ccdba2a and lacks the proof path.
The exact receipt check was clear. The all-state GitHub search
found two PRs for a further reduction and no open PR changing
the exact H2 proof file. [Sequence and source conjecture](https://oeis.org/A272615)

## Finiteness

A descending ternary word consists of twos, then ones, then zeros.
For suitable $A\ge B\ge C\ge0$, summing the blocks gives
$$
2^{a+1}+2\cdot3^C-2^{b+1}-3^A-3^B=0.
$$
This five-term relation has no proper vanishing subsum. A vanishing
proper subsum or its complement would contain at most two terms.
All terms are nonzero, and cancellation between a positive and
negative term would require equality of two distinct powers of two,
equality of a positive power of two and a power of three, or
$2\cdot3^C=2^{b+1}$. The last is impossible because $b\ge1$.
After dividing by $2^{a+1}$, the remaining four terms are signed
$\{2,3\}$-units. The nondegenerate S-unit theorem gives finitely many
normalized solutions. The ratio $2\cdot3^C/2^{a+1}=3^C/2^a$
recovers $a,C$ by valuations, and the other ratios then recover
$b,A,B$. Thus the potential exceptions are finite, even before
imposing the base-four condition. This argument gives no effective
exhaustive bound for the present scan.
[Nondegenerate unit-equation theorem](https://arxiv.org/abs/math/0409604)

## Exact bounded exclusion

In base two the expression consists of $a-b$ ones followed by
$b$ zeros. Grouping bits in pairs shows that the base-four
condition holds exactly when $a$ is even or $b=a-1$. An odd
$a$ gives leading digit 1, so a second leading one in the binary
block would create a following base-four digit 2 or 3. An even
$a$ gives a string of 3s followed by at most one 2 and then
zeros. A direct scan checked the criterion and the term list
independently through exponent 200.

For a descending ternary string with at least 26 digits, its
26 low digits must form a word of zeros, then ones, then twos
when read from the right. The checker enumerates all such suffixes.
For each candidate exponent $a$, subtract a suffix from
$2^a$ modulo $3^{26}$ and look up the required residue of $2^b$.
The table verifies that these power residues are distinct over the
search range. Any pair that passes must also have descending
digits in the low 39 ternary positions. The checker handles
shorter words directly. It found 36 pairs passing the short
filter above the direct range and none passing the longer filter.

The computation excludes any new term with $a\le10^6$, hence
any new term below $2^{10^6}$. The effective exclusion for all
larger exponents remains open.

~~~sh
c++ -O3 -Wall -Wextra -o /tmp/lts-a272615 problems/a272615/check.cpp
/tmp/lts-a272615
~~~

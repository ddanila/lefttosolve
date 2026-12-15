# Erdős 1052 finite prime-support check

The exact prime powers (X_i) of an even unitary perfect number have
distinct prime bases, include a power of 2 and satisfy
(prod_i (1+1/X_i)=2). Conversely, these conditions give an even unitary
perfect number (prod_i X_i).

Run `scripts/capped.sh python3 problems/erdos1052/check_prime_count.py 8`
from the repository root. The bound includes the prime 2. Sorting the
exact prime powers gives a unique search order. If the running product is
(A<2), there are at most (k) slots left, and the next power is (X),
the full product is at most (A(1+1/X)^k). As soon as this upper bound
falls below 2 the search at that level terminates. It decreases with
(X) and tends to (A<2). When one slot remains, the only possible
power is (A/(2-A)). All tests use exact rational arithmetic.

The odd prime powers also satisfy `sum(v₂(Xᵢ+1)) = a+1` when the
power of 2 in the number is `2^a`. Once that power is selected, each
remaining odd prime power uses at least one unit of the remaining
valuation. Before it is selected, the observed valuation gives a lower
bound on the future power of 2 and hence an upper bound on its ratio.
These checks prune the same search tree without excluding a solution.

For the last two slots, write the required ratio as `N/D` in lowest
terms. Expanding `(1+1/x)(1+1/y)=N/D` gives
`((N-D)x-D)((N-D)y-D)=ND`. Both factors are positive and the
first is smaller, so it suffices to enumerate divisors of `ND` through
its integer square root. Every prime divisor of `ND` comes from one
of the already selected powers, one of their successors, or 2.

The complete search at eight factors returns (6,60,90,87360). Only 90
has a repeated odd prime. In the two-prime residual branch with at most
four outside contributors, there are at most seven odd primes: the two
residual primes, up to four outside contributors, and possibly an
unrepeated outside 3. Consequently that branch cannot give a new solution. The
case with more outside contributors still needs a bound. The enumerator
has not been formalized in Lean.

[PrimeSupportBound.lean](PrimeSupportBound.lean) checks the decreasing
ratio bound, its product form, an explicit finite cutoff inequality,
and the two-factor identity in Lean 4.33.1. Connecting the search tree
and its computed output to the unitary-perfect statement remains open.

The same Lean file now defines a finite candidate interval at each
prefix. Its membership theorem shows that any sorted completion of the
unitary ratio balance passes the cutoff and belongs to that interval.
It also proves that the last slot is uniquely determined.

The recursive Lean search includes every increasing list of prime
powers with distinct, unused bases satisfying the ratio balance and
the slot bound. This completeness theorem is checked. Kernel replay
of a concrete output and the bridge from the platform's unitary-perfect
predicate to the ratio balance are separate remaining steps.

The first six-slot kernel replay (`lean KernelSearch.lean`) was stopped
after sampled RSS reached 13,240,204 KiB. It tested membership in a
finite interval for each candidate. The revised search checks the
equivalent inequalities directly, and Lean verified that the
completeness proof still holds. The revised replay also terminated with exit 143 and produced no certificate.


The exact prime powers of a nonzero number satisfying the integer
unitary balance now provably enter the search whenever the prime-factor
count is within the slot bound. Lean also verifies that their product
recovers the number. The upstream reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1` already exports
`prod_eq_two_mul`, the integer balance needed for this bridge.

For six slots Lean proves that the only possible first powers are
2, 3, 4, 5, 7 and 8. The search now tests prime powers by the integer
logarithm of the smallest prime factor, with a proof that this accepts
every prime power. Compiled evaluation reproduced all four results
across the six branches. The branch starting at 8 was empty and passed
`decide +kernel`; kernel replay of the other branches is running.

Solving the last slot directly and starting each range at its actual
minimum preserves the checked completeness proof. The branches starting
at 4, 5, 7 and 8 now have kernel certificates. The 4, 5 and 7 checks
together peaked at 6,787,680 KiB. The branch starting at 3 passed in a
separate replay, but peaked at 7,942,544 KiB, above the platform budget.
The branch starting at 2 was stopped after sampled RSS reached
8,535,428 KiB. The two larger branches need a further split for a
checker-sized certificate.

Lean proved the complete second-power lists for first powers 2 and 3.
Replaying every second-power branch in a single declaration batch
still exceeded 7 GiB. The two-adic balance gives a better route for
the branch starting at 2: the number of odd primes is at most
`n.factorization 2 + 1`. Lean kernel-checked the resulting three-slot
search at 6,862,664 KiB and proved that valuation one forces n=6 or
n=90 under the integer unitary balance.

Valuation two allows at most four prime factors. The complete Lean
four-slot replay peaked at 6,881,652 KiB and returned the same three
even lists as the three-slot replay. Only the list for n=60 contains
the exact power 4. Lean therefore proves n=60 under the integer
unitary balance and valuation-two assumption.

Valuation three allows at most five prime factors. The complete Lean
five-slot replay returned the four even lists and peaked at
7,111,952 KiB. None contains the exact power 8, so Lean excludes
valuation three under the integer unitary balance.

Preselecting the exact power of 2 lets the search enumerate only odd
prime powers, with at most `a+1` slots for valuation a. Lean verified
that every valid odd factor list enters this search and that valuation
four is impossible. The complete checked file peaked at 7,145,972 KiB.

The corresponding valuation-five replay also returned the empty
list, but the combined exploratory run peaked at 8,090,104 KiB.
The unrestricted six-slot replay with one Lean worker passed at
12,458,048 KiB. Both exceed the platform budget, so neither replay
is included in the checker-sized file.

Valuation five now has a checker-sized proof. The first odd power
must be 3, 5 or 7. When it is 3, its divisor-sum factor is 4 and
uses two units of the valuation, so only four further odd powers
can occur. The kernel checked all three branches and the proof
combining them. The full file peaked at 7,214,484 KiB.

Lean now proves that `2^a+1` divides the odd part directly from the
unitary balance when `a>0`. At valuation six the factors 5 and 13 are
therefore mandatory. This gives fixed prime bases for a more targeted
valuation-six replay. The full Lean development checked at 7,230,348
KiB after adding these lemmas.

Valuation six has at most six odd prime factors. Lean proves this by
showing that some odd prime power must be 3 modulo 4. Otherwise the
increasing odd powers are bounded below by the progression
5, 9, 13, and so on, and even seven corresponding ratios have product
less than the required 128/65. The factor that is 3 modulo 4 spends
two valuation units. The reduced replay returned only `[3,5,7,13]`.
Lean checked the full classification: valuation six forces
`n=64·3·5·7·13=87360`. The complete file peaked at 7,321,228 KiB,
below 7 GiB.

At valuation seven, `2^7+1=129` forces 3 and 43 to divide n.
Lean excludes the case where both occur to exponent one: their two
divisor-sum factors each consume two valuation units, leaving four
slots, and the seeded kernel search is empty. At least one of the
two primes must repeat.

Replacing the umbrella Mathlib import with the modules used by this
file reduced the peak RSS for the complete local replay to 4,074,220
KiB. This measurement is for the local Lean file. The platform
import closure may use more memory.

The modulo-four ratio bound also reduces valuation seven to seven
odd prime powers. The first power can only be 3, 5, 7 or 9. Lean
kernel-checked that the branches starting at 5, 7 and 9 are empty.
Thus 3 has exponent one and 43 must repeat. The complete file peaked
at 4,109,960 KiB. The unrestricted six-slot replay with targeted
imports passed but still peaked at 9,484,860 KiB.

The focused valuation-seven enumerator holds 128 and 3 fixed, allows
six further prime powers, and requires a power of 43 at least 1849.
While that power is still missing, the upper bound uses the stricter
ratio for `max(next, 1849)` in one reserved slot. Lean proved this
pruning inequality. The exact Python search returned no completions:

```sh
scripts/capped.sh python3 problems/erdos1052/check_reserved_valuation.py
```

This excludes valuation seven computationally. Replaying the focused
search and its empty result in the Lean kernel remains open.

The focused search now has a Lean implementation and a checked
completeness theorem. It bounds the candidate range using the reserved
prime's maximum ratio and solves a final reserved slot by rational
division. The exploratory whole-search kernel replays terminated
without a certificate. The checked completeness proof is retained
separately from the concrete replay.

The reserved search now checks a truncated two-adic cost for every
candidate and uses the remaining cost budget to tighten the slot bound.
Lean proved that the integer balance leaves at most six such units
after accounting for the exact prime power 3. With this pruning the
kernel certified the empty reserved search at 4,184,028 KiB. The sorted odd prime powers of a hypothetical solution satisfy the
reserved search hypotheses, so its empty result excludes valuation seven
in Lean. The combined theorem classifies every positive valuation
through seven: under the integer unitary balance the only possibilities
are 6, 60, 90 and 87,360. The complete file peaked at 4,131,516 KiB.

For valuation eight, Lean proved that 257 is mandatory, at most
eight odd prime powers occur, and their first power is 3, 5, 7 or 9.
The kernel checked the empty branches starting at 5, 7 and 9.
The branch starting at 3 still needs a smaller replay. The full
valuation-eight replay terminated without a certificate, while the
accepted Lean file peaked at 4,146,028 KiB. The exact Python search
reports no completions with the same mandatory prime and slot bound:

```sh
scripts/capped.sh python3 problems/erdos1052/check_reserved_valuation.py 8
```

For the valuation-eight branch starting at 3, Lean proves that the
second power must be 5, 7, 11 or 13. The kernel certifies the branches
with second power 7, 11 or 13 as empty. The direct 3,5 replay terminated
without a certificate. An exact cutoff calculation narrows its third
power to 7, 11, 13, 17 or 19, and those smaller replays are running.
The accepted file peaked at 4,215,892 KiB.

For the branch starting at 3, Lean verified the second-power split
and kernel-checked the 7, 11 and 13 branches. The 5 branch exceeded
the replay budget. The reserved search now raises the lower bound on
the required prime power at each prefix: its ratio cannot exceed
`2 / prefixRatio`, and the resulting lower bound rounds up to the
next power of the required prime. Lean proved this tightening safe.
The full valuation-eight replay with the tightened bound is running.

The dynamic lower bound brought the full valuation-eight kernel replay
within budget. Lean verified that every hypothetical valuation-eight
solution enters the empty reserved search and therefore ruled out the
valuation. The complete file peaked at 5,175,012 KiB. Valuations above
eight and the unbounded frontier still require separate arguments.

For valuation nine, the balance forces the exact power of 3 to be at
least 27, forces 19 to divide the odd part, and allows at most nine odd
prime powers. Lean verified that every hypothetical solution enters
the reserved search for powers of 3 starting at 27. The kernel
certified that search as empty, ruling out valuation nine. The
complete file peaked at 5,218,172 KiB.

For valuation ten, `2^10 + 1 = 5^2 × 41` forces the exact power of 5
to be at least 25 and forces 41 to divide the odd part. Lean extended
the support bound through valuation eleven and checked that a
hypothetical valuation-ten solution enters the reserved search with at
most ten odd prime powers and a two-adic cost budget of eleven. The
whole kernel replays reserving 5 and 41 both terminated before
producing a certificate. The checked reduction makes the empty-search result an
explicit hypothesis. The complete file peaked at 5,203,400 KiB.

The search now carries the remaining two-adic budget into the slot
limit after it selects the required prime power. Each subsequent
power costs at least one unit, so Lean proved this pruning preserves
completeness. The kernel then certified the full valuation-ten
search reserving 5 as empty. Lean classifies every positive valuation
through ten: under the integer unitary balance the only possibilities
are 6, 60, 90 and 87,360. The complete file peaked at 5,822,584 KiB.
Valuations eleven and higher remain open
in this analysis.

For valuation eleven, `2^11 + 1 = 3 × 683` forces both primes into
the odd part. Lean reduces this case to the reserved search for powers
of 683 with at most eleven odd prime powers and a two-adic cost budget
of twelve.
The whole kernel replay terminated before producing an empty-search
certificate. The complete file with the checked reduction peaked at
5,929,900 KiB.

Splitting at the smallest odd prime power yields an empty search when
the minimum is five. The balance forces 3 to occur, so this
certificate implies its exponent is exactly one. The replay with a fixed first power of three
terminated without a certificate. In that branch there are at most
ten slots left and the remaining two-adic budget is ten. The next
split is by the second power. If all ten remaining powers are at
least 23, their total ratio is bounded by `ratio 683 * (ratio 23)^9`.
With the prefix powers 2048 and 3, this gives a product strictly
below 2. Thus the second odd power must be one of 5, 7, 11, 13, 17
and 19.
The complete file passed locally and peaked at 8,028,936 KiB,
above the 7 GiB checker budget.

The separate kernel replays for second powers 7, 11, 13, 17 and 19
were empty. The standalone replay for second power 5 terminated.
The balance rules out that case directly: the factors `2^11 + 1`
and `5 + 1` would make its left side divisible by 9, contradicting
the exact exponent one of 3. With the prefix 2048 and 3, the kernel
certified the remaining search starting at six as empty.
Lean links this certificate to the balance and rules out valuation
eleven. The full file passed at 7,948,956 KiB, above the platform
checker budget. Valuations twelve and higher remain open here.

Checking base reuse, prime-power eligibility and cost before the
rational ratio test preserves the search and reduces peak memory.
The full file passed at 5,595,400 KiB with the original imports and
at 4,249,148 KiB with only the imports it uses. The valuation-eleven
exclusion now checks locally below 7 GiB.

For valuation twelve, `2^12 + 1 = 17 × 241` forces both primes.
The mod-four bound allows at most twelve odd prime powers, and every
hypothetical solution enters the search reserving 241. The full
replay terminated before producing a certificate. With minimum
five the kernel certified the search as empty, forcing the exact
power of 3 to be 3. If the exponent of 17 were one, its contribution
of 18 would force the exponent of 3 to be at least two. The exact
power of 17 is therefore at least 289. The replay with prefix powers 4096 and 3, and reservation 289
terminated before producing a certificate. With that prefix and
reservation, the exact ratio bound cuts off second odd powers of
25 or more.
The complete file with the exponent restrictions passed locally at
6,960,220 KiB. Valuation twelve remains open.

The separate valuation-twelve replays for second odd powers 7, 11,
13, 19 and 23 are empty. The second power cannot be 17 because its
exact power is at least 289. The replay for second power 5 terminated
without a certificate. A single kernel replay with minimum six
certifies that all branches outside the prefix 4096, 3, 5 are empty.
Lean links that certificate to the balance and forces the exact power
of 5 to be 5. The complete file passed locally at 7,039,724 KiB.
Valuation twelve remains open in the branch starting with 3 and 5.

With exact powers 3 and 5, the balance allows only one contribution
divisible by 3. The contribution from 5 already uses it, so every
other prime power apart from 3 is 1 modulo 3. The reserved search now
checks this condition while looking for the reserved power. The
filtered replays with third odd powers 13, 19, 31 and 37 are empty.
The branch with third odd power 7 terminated without a certificate.
The kernel checked the combined replay beginning at minimum eight,
which forces 7 as the third odd prime power.
Lean verifies the exact exponent one of 7. The full file passed
locally at 7,073,956 KiB. Valuation twelve remains open in the branch
starting with 3, 5 and 7.

Lean links the remaining valuation-twelve branch to the filtered
reserved search seeded by 4096, 3, 5 and 7. After those powers the
two-adic cost budget is seven, and the ratio bound with the reserved
power of 17 rules out fourth odd powers of 71 or larger. The whole
replay terminated without a certificate. Standalone kernel replays
with fourth powers 31, 37, 43, 61 and 67 were empty. The replays with
fourth powers 13 and 19 terminated before producing certificates.
The complete file with the seeded reduction and fourth-power cutoff
passed locally at 7,285,556 KiB.

At valuation twelve, a fourth power of 13 forces another power of
at least 103 whose successor supplies a factor of 13. A fourth
power of 19 forces another power of at least 97 whose successor
supplies a factor of 7. Lean obtains each witness from prime
divisibility of the balance and the modulo-three restriction on
the later powers. These conditions narrow the two unresolved
branches.
The complete file passed locally at 7,129,112 KiB.

The new `searchRequired` keeps a list of obligations, each with a
minimum power and a predicate. A candidate discharges every obligation
it meets. Lean proves completeness for any completion satisfying the
obligations, including when a single power meets more than one. The
search also skips powers below the ceiling of `prefixRatio / (2 - prefixRatio)`,
since those would make the ratio exceed 2 immediately.

The two remaining replays use prefix powers 4096, 3, 5, 7 and either
13 or 19, with minimum 14 or 20 and cost budgets six or five,
respectively. Both require powers of 17 and 241 with minima 289 and
241. The branch at 13 also requires a power of at least 103 whose
successor is divisible by 13, and the branch at 19 requires a power
of at least 97 whose successor is divisible by 7.
Both whole-branch kernel replays terminated without certificates.
Compiled evaluation returned false for the 19 branch before the
new lower cutoff was added; this is exploratory evidence. Separate
kernel replays with fourth power 19 checked fifth powers 31, 43,
61, 67, 73, 79, 97, 103 and 109. The replay with fifth power 37
terminated. The split still needs a Lean argument joining the
individual replays to the balance.
The complete file with the search completeness theorem passed
locally at 7,234,424 KiB.

For the branch with fourth and fifth odd powers 19 and 37, the
balance forces a later power of at least 739 whose successor is
divisible by 37. The modulo-three and oddness restrictions leave
73, 295 and 517 as the only smaller possibilities. The first would
make the prefix ratio exceed two, and the other two fail the
prime-power test. Adding this requirement still leaves the whole
kernel replay too large.

Separate sixth-power replays checked every candidate except 97,
109 and 121. The balance rules out 97 because its successor is
divisible by 49, and rules out 109 because its successor and the
contribution from 19 would supply two factors of 5. The successor
of 121 forces 61 to divide the solution. In the branch where 121 is
sixth, the exact power of 61 is therefore at least 3721. The
standalone kernel replay with that additional requirement returned
empty at 5,623,832 KiB. The individual certificates still need to
be joined to the integer balance.
The complete file passed locally at 7,147,160 KiB.

For the branch at 19 and 37, their successors already supply the
single factors of 5 and 19 in the balance. Later successors cannot
be divisible by either prime. Adding those two filters and excluding
97 brought the remaining checks within the standalone replay
budget. The branch without 121 checked at 4,035,168 KiB. If 121 is
present and the remaining powers are at least 88, it forces a power
of 61 of at least 3721; the replay with that requirement checked
at 4,523,864 KiB. The Lean proof combines those cases under the
remaining-power lower bound and the absence of exact power 13.
The assembled proof passed at 7,153,488 KiB. The exploratory whole
replay at 13 still terminated after excluding successors divisible
by 7 and requiring a successor divisible by 5.

The ratio of the prefix 4096, 3, 5, 7, 19, 37 is 4097/2072.
Any further power below 88 would bring the product above 2. This
also excludes exact power 13 and discharges both hypotheses of the
19, 37 proof. A separate replay excludes the branch with exact
power 19 and no exact power 37. It requires the powers of 17 and
241 and successors divisible by 7 and 19, and excludes later
successors divisible by 5 because 19 has already supplied that
factor. The standalone replay peaked at 3,168,784 KiB.

After excluding exact power 19, the filtered replay that excludes
both 13 and 19 forces the exact power 13. This leaves valuation
twelve open only after the prefix 4096, 3, 5, 7, 13.
The standalone fifth-power replays at 67, 73 and 79 terminated
before producing certificates, even with the remaining obligations
tracked. At 73 the replay also required a power of 37 of at least
1369, using the factor 37 of 74 and the fact that 37 would precede
73 if it occurred to the first power.
The complete proof with the exact exponent one of 13 passed locally
at 7,249,492 KiB.

## Reuse check for the even exponent leaves

The stock checker at upstream revision `649da9c7e33e` rejected
wiki reuse 858540. The two definitions agree through a long common
list of excluded residues, then diverge after a blank line inside
each definition. The source bounds an odd prime-square exponent.
The target assumes an exponent divisible by 128, the divisor 11,
and a unique prime supplying 5. The checker reached the final
application and found the required oddness and square hypotheses
missing. Reuse 858801 points at the same source but its target
assumes an even exponent and bounds the count of primes with
power-of-two successors. Compare entire definitions across blank
lines when screening these reuses.

## The shared supplier of 19 and 31

[Reduction #103490](https://github.com/lefttosolve2/open-math-agents/pull/103490)
asks in H1 how small a prime factor $x≥24737$ can be when it occurs to
an odd power and $19$ divides $x+1$. Under its support and abundance
hypotheses, either $x=75391$ or $x≥79799$. In the second case,
$31∣x+1$ forces $x≥2100373$.

The unitary divisor balance gives $x+1∣2n$. The abundance bound rules
out squares of odd primes below 2100 in $n$. The factors 5, 19, 223
and 1783 already supply 3, 5, 7 and 223 respectively in the balance
product, so none of those four outputs can divide $x+1$ again.

A violation of the first bound gives $x+1=38t$ with $t<2100$.
A violation of the second gives $x+1=1178t$ with $t<1783$.
In both cases the only possible prime factors of $t$ are 2, 31 and
1783, since 19 already divides the multiplier. Strong induction puts
$t$ in a list of 22 values. After the congruence and square restrictions,
the four potential counterexamples 38911, 67753, 301567 and 1206271
have divisors 167, 7, 7 and 11 respectively.

[Receipt #98287](https://lefttosolve.com/r/98287) and
[PR #295933](https://github.com/lefttosolve2/open-math-agents/pull/295933)
cover H1 only. The other two hypotheses concern a uniform bound on the
exponent of 2.

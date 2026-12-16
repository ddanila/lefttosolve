# A362855 — squarefree tests for missing terms

Use the active-prime and debut facts of the
[merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/f08c642181dc07597d63fa63f31dac06da703188/reductions/oeis-a362855.R1.H2.R1.lean).
The counting argument develops @Ho2ru's successor method in
[desk notes #2691717 and #2692531](https://lefttosolve.com/p/oeis-a362855).

Start an interval at the first term divisible by prime r ≥ 5 and end
just before the first term divisible by the next prime q. All such
intervals are finite. The primes seen so far have product P, the
primorial through r. After a term x in this interval the controller is
K = P/C where C = rad(x), because the last two terms jointly contain
every active prime. The next term is the least unused positive multiple
Kd. Include the transition to the next debut in these tests.

## First use of a controller

If K divides P and r does not divide K, then the **first** use of K
in this interval, if any, is immediately after the term P/K itself.
Indeed any term x with radical C = P/K contains r. If x > C, the
squarefree C must have occurred earlier, since the squarefree controller
selecting x divided C too. That earlier occurrence could not precede
the debut of r. Its successor already used K.

Suppose m < r is the least missing positive integer at the start of
this interval. Then m occurs during the interval exactly when some
**squarefree term P/K with K dividing gcd(P,m)** occurs during it.
If m occurs, its controller divides m and the first-use argument
applies. Conversely, after P/K, if m is still absent it is the least
unused multiple of K. It cannot be the debut term for q since q > m.

In particular surjectivity is equivalent to the following condition
on squarefree terms alone. For each fixed prime p, infinitely many
intervals with r > p contain P or P/p. Necessity follows by looking
at the infinitely many powers of p. Their controllers are 1 or p,
and each interval is finite. For sufficiency, any permanently missing
multiple of p would bound all the distinct outputs of these controllers.
The value 1 is already present.

## When the controller contains the largest prime

In this complementary case write x = Cv. Then

    #{1 ≤ j < d : gcd(j,C) = 1} ≤ v.

For each counted j, Kj was used before Kd by minimality. It is not x
since r divides K. It belongs to this interval because it contains r.
All prime factors of j are active, since d ≤ q and j < d. Thus Kj has
radical K. Its successor is a multiple of C no larger than x, which
was available until its own selection. These successors are distinct,
so they fit among C, 2C, …, vC.

If the next term introduces q, then d = q. Both 1 and r count,
so x cannot be squarefree. More generally, if x is squarefree the
multiplier cannot exceed the least prime divisor of K. This does
not prove r always divides x at the next debut, as seen in the sample.

## Replay and gap

Run `scripts/capped.sh python3 problems/a362855/check.py`. Through
2,500,000 terms it finds 20 new prime debuts after the seed, checks
the counting inequality on 1,249,952 transitions and the missing-value
criterion in five completed intervals with r larger than the starting
minimum. The largest active prime is 79 and the minimum is 64.
The first 10,000 positions also compare controllers with the original
two-term rule.

The interval argument does not force the required squarefree terms to
occur infinitely often. The separate assertion about every prefix's
least missing value being prime or powerful also remains open.

## Counting successors divisible by one prime

Write x for the current term at index at least three, and Kd for its
successor with controller K. Suppose p divides x and q divides K, with
p and q prime and p < q. The prime q need not be the largest active prime.
[Successors.lean](Successors.lean) proves

    d − 1 ≤ floor((d − 1)/p) + x/p.

For every 1 ≤ j < d with p not dividing j, the term Kj already occurred.
It differs from x since p divides neither K nor j. Since q divides Kj,
the ordered debut lemma ensures p was active by that occurrence. The
controller following Kj therefore contains p. It also divides x, since
every prime then active that is absent from x divides K. Hence the
successor of Kj is a positive multiple of p at most x, by greediness
while x is still available. Distinct j have distinct successors.
Counting these multiples and adding back the skipped j proves the bound.

If x/p + 1 < p, this implies d ≤ x/p + 1. Indeed, at d = p the
left side minus the floor is already p − 1 and never decreases.
Thus p does not divide Kd and must divide the term two places after x.
At a debut of prime r the multiplier equals r, so necessarily

    x ≥ p (r − 1 − floor((r − 1)/p)).

Lean 4.33.1 checked `prime_count`, `small_cofactor` and `before_debut`
using only propext, Classical.choice and Quot.sound. Build the upstream
statement, R1 and R1.H2.R1 in that order under their OMA module names
(Git blobs d1493d6488, 14f5d1b5ae and a5c2e7dddb respectively), then
check Successors.lean with autoImplicit disabled.

The 2,500,000-term replay above checks the inequality 24,094,006 times,
including 11,275,478 tests with the largest active prime absent from K.
It checks all 150 predicted two-step returns. This forces divisibility
only. A later multiple of p need not equal p, and these bounds do not
force the controllers needed for surjectivity or classify every minimum
missing value.

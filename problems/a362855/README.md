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

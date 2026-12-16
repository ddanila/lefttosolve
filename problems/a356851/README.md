# A356851 and the first multiple of each prime

[The sequence](https://oeis.org/A356851) starts with 1, 2, 4. Each
subsequent term is the least unused positive integer sharing a factor
greater than one with each of the previous Ω terms, where Ω counts the
prime factors of the candidate with multiplicity.

The [problem desk](https://lefttosolve.com/p/oeis-a356851) records
the replacement argument in @jh005479-sudo's note #793401 and the
prime-run approach in @brendan-sherrin's note #2531798. The argument
below combines the first-appearance rule with a bound on the cofactors.
It is a paper argument only.

## First appearances

The last two terms always have a common prime factor r. This holds for
2 and 4, and the next term has to share a factor with the last since
1 was already used. There is always an eligible term. Choose a prime q
larger than all terms so far and use rq, which has Ω equal to two.
Thus the sequence continues indefinitely without repeats.

Infinitely many primes occur as divisors. Otherwise take a prime q
outside the finite set of occurring primes. At every step rq is still
unused and available, so the sequence would be bounded by q times the
largest occurring prime.

For each new prime q after the seeds, write its first multiple as dq.
Each of the previous Ω(d)+1 terms shares a factor with d itself,
because none is divisible by q. Thus d > 1. The value d was used
earlier, since otherwise it was a smaller eligible candidate. In
particular q does not divide d. For **every** prime p < q, the number
dp passes the same tests as dq and is smaller. Hence dp occurred
earlier. Taking arbitrarily large q proves that every prime occurs
as a divisor.

## A necessary restriction on a missing prime

Suppose prime p never occurs as a term. Immediately after any multiple
of p at index three or later, p is eligible. The next term must be
strictly smaller than p. These successors are distinct, so there are
only finitely many such multiples. For p > 2 all multiples are after
the seeds, and 2 itself is a seed. Let B be the largest occurring
multiple of p.

For every prime q > p the preceding argument gives dp ≤ B at q's
first appearance. In fact **at most p−1 distinct cofactors d occur for
all q > p combined**, since the distinct values dp have distinct
successors below p. Thus infinitely many distinct first-appearance
cofactors would force all primes to occur as terms.

A second restriction follows from the factor-sharing rule. If r is
a prime larger than p, **pr cannot appear at all**. Its successor
would have to share p or r while being strictly smaller than p.
More generally every occurring multiple of p must have a prime
factor strictly below p.

There is also a constraint in the bounded case. Some fixed d must
recur for infinitely many q. For each such dq, the preceding term
shares a prime with d. By the pigeonhole principle some fixed prime
r dividing d divides adjacent terms arbitrarily late. For every
prime s, the candidate rs is eligible after every such pair until
used. Infinitely many distinct choices below rs are impossible.
Consequently all products rs occur for this one r. Taking s = p
shows r < p, since r > p is excluded above and r = p would give
infinitely many multiples of p. In particular every prime with
arbitrarily late adjacent multiples is strictly below any missing
prime.

This does not prove that arbitrarily many different r have recurring
pairs. Nor does it force arbitrarily long runs for any given prime,
which are necessary for its high powers. A route to the permutation
claim still needs to address both issues.

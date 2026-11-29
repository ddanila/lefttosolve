# A277623 exact gaps between odd terms and digits

The examples and the PARI program use exact gaps. An odd term t is
followed by exactly t even terms before the next odd term. An odd
digit d is followed by exactly d even digits before the next odd
digit in the concatenation. Allowing extra even digits would select
24 at index 10 instead of 210. Allowing extra even terms would
select 34 at index 31 instead of 101. The checker implements the
two exact gaps and matches all 461 published terms. [OEIS A277623](https://oeis.org/A277623)

To reproduce, pass the [b-file](https://oeis.org/A277623/b277623.txt)
to `python3 check.py`. The output lists the term index, odd term
and incoming digit debt at each odd boundary after the initial term.
The debt is the number of even digits still required before the
next odd digit.

## Reduction to recurrence of nine states

At any odd-term boundary after the first term, the previous term
is even. Its final digit therefore either discharges the debt or
reduces it to a value from 1 through 8. An odd candidate can follow
only if its number of leading even digits equals the incoming
debt. Its subsequent internal even gaps must also be exactly the
preceding odd digits. These are necessary conditions and they
suffice for the term to occur in some infinite admissible sequence.

For sufficiency, each required even term can realize any output debt
d from 0 through 8. From input debt q, take q even digits, followed
by any number of copies of 12, then 9 and 9−d even digits. Choose
the first even digit nonzero when q is positive. Inserting copies
of 12 supplies infinitely many choices without changing the input
or output condition, so the term can always be fresh. A required odd
term likewise has infinitely many fresh choices by taking q even
digits, copies of 12, then 1. Thus every eligible finite prefix
can be extended infinitely. In particular, after the initial term
1, choose the single required even term with output debt matching
the desired odd term, avoiding repetitions. The target 1 already
occurs initially.

At each odd boundary in debt class d, the greedy rule chooses the
least unused internally valid odd number with d leading even
digits. There are infinitely many candidates in each class.
Consequently the conjecture is equivalent to each class from
0 through 8 occurring at infinitely many odd boundaries. The prefix
certifies some class visits, while a uniform recurrence argument
is still needed for all nine classes.

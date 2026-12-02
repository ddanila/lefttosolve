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

## Extended computation

`extend.cpp` finds the least eligible term with a decimal digit
search instead of testing every integer. For a word containing an
odd digit, the incoming debt must equal its number of leading even
digits. Therefore such words can be tracked by a separate increasing
cursor for each parity and debt. All-even words may be eligible at
several debts, so the program tracks those explicitly.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror extend.cpp -o /tmp/a277623
/tmp/a277623 461 --all
/tmp/a277623 250000000
```

The first command prints every term with its incoming digit debt as
a third column. The first two columns match the b-file. The second
command prints only odd terms. Through 250 million terms, the counts
of odd boundaries after the initial term in states 0 through 8 are
35, 10, 102, 8, 7, 3, 2, 2, and 2. State 8 first occurs at index
22,472,627 with odd term 200,000,001. The extended output has
SHA-256 `1d56fc134b15f2f22bdddc57893f270ec3a982c959a4744fd3f65158a6eae199`.

All nine states do recur infinitely often immediately after even
terms, without restricting their position in an even run. There
are infinitely many even terms, so at least one incoming debt
occurs infinitely often at even-term steps. Every fixed, admissible
even word for that debt must eventually be selected. Otherwise
each such step would select a distinct smaller number. The
construction above supplies infinitely many such words for each
desired outgoing debt. This leaves the question of which of these
visits occur at the final even term of a run.

## The merged Lean statement includes an impossible tenth state

[Statement PR #121300](https://github.com/lefttosolve2/open-math-agents/pull/121300)
allows any incoming digit debt at most 9 in its hypothesis, without
requiring an odd term to be due. Take `k = 2,000,000,001`. Its first nine
digits are even and its final digit is 1, so it passes the digit test
exactly at debt 9.

The greedy choice set is nonempty at every step by the fresh-word
constructions above, so the infimum always selects a positive valid
term. Digit debt is initially 1 and never exceeds 9. Every odd term
sets a positive term debt, so at least one even term must intervene
before the next odd term. That intervening run ends in an even
digit, which reduces digit debt from at most 9 to at most 8.
Therefore `k` can never be selected, and it is distinct from the
initial term 1.

The source conjecture quantifies over odd terms that are possible
a priori. Replacing `need ≤ 9` by `need ≤ 8` gives exactly that
domain, by the extension construction above. The corrected
conjecture still requires infinitely many odd boundaries in each
of the nine reachable states.

The [statement correction](statement-correction.patch) changes only the
bound and its explanatory comment. The patch applies to the merged
statement. Lean 4.33.1 elaborated the corrected statement and checked
that the example is odd, passes the digit test at debt 9, and fails it
at every debt through 8. The corrected conjecture is still a statement
with a proof placeholder.

The checked correction is on the [fork branch](https://github.com/ddanila/open-math-agents/tree/oma/oeis-a277623-statement-fix) at commit `5d3d7ceceeb`.

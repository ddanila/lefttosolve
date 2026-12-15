# A352943 — unused terms sharing a factor with the sum of the two largest

The stock checker accepted [positivity](../../proofs/oeis-a352943.R1.H1.lean)
and [injectivity](../../proofs/oeis-a352943.R1.H2.lean) separately against
[PR #205829](https://github.com/lefttosolve2/open-math-agents/pull/205829),
parent blob `8217ab88789c79520209819d0ce733e7f004d385`. Both files use the
[OEIS rule](https://oeis.org/A352943) with initial values 1 and 2.

In a positive prefix of length at least two, sorting preserves positivity.
Write S for the sum of the first two sorted entries and M for the largest
old value. Then S ≥ 2 and S(M+1) is admissible. Hence the least admissible
value exists and is positive and fresh. To compare two indices, read them
in a common reversed prefix, which has no duplicates.

## Remaining H3 — a divisibility criterion

Surjectivity is equivalent to the following condition. For each prime p,
infinitely many stages have p dividing S.

* Necessity follows by considering the distinct terms p², p³, … . None
  is an initial term. At the stage when such a power is chosen, its common
  factor with S forces p to divide S.
* Conversely, if m > 1 is missing, choose a prime p dividing m. Every
  stage with p dividing S has m available, so the greedy choice is at
  most m. Injectivity permits only finitely many such stages.

This argument is informal. The unresolved point is to prove recurrence
of divisibility for each p as the largest two entries change. Many steps
can share the same S, but each fixed S lasts only finitely long by
injectivity and boundedness of the old maximum during those steps.

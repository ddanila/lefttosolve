# A399998 screening

The [statement #48060](https://github.com/lefttosolve2/open-math-agents/pull/48060) asks for safe indices and an asymptotic ratio of one for the nested square recurrence. The [merged reduction #123501](https://github.com/lefttosolve2/open-math-agents/pull/123501) gives a first-passage test. Write (T(v)) for the first index at which the canonical recurrence attains (v). Its asymptotic obligation is a lower bound on (T(k^2)/k^4) with limit inferior at least (1/\sqrt 2).

An integer scan computed each (a(n+1)) as (a(n-a(a(n))^2)+1), checking the subtraction before evaluating the term. The scan verified all subtractions for (0\le n\le10{,}000{,}000). It recorded first passages by updating the record whenever a new value exceeded the preceding maximum. No record level can be skipped because the next term is at most the preceding maximum plus one.

| Square root of level | First passage (T(k^2)) | (k^2/(2^{1/4}\sqrt{T(k^2)})) |
| --- | ---: | ---: |
| 45 | 3,134,694 | 0.961767 |
| 50 | 4,850,391 | 0.954540 |
| 55 | 7,143,017 | 0.951759 |
| 59 | 9,438,147 | 0.952803 |

These sampled first passages are above the asymptotic lower-bound scale. The pointwise ratios display sizeable finite fluctuations, so their apparent plateaus alone do not contradict the conjecture. The finite check supplies no uniform control of the first-passage delays in the reduction.
